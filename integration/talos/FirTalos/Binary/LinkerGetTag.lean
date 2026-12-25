import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentRuntime
import FirTalos.Binary.LinkerSameMemory
import FirTalos.ResidentArrayReads

/-!
# `getTag` as an operation of the linking theorem (both helper call and inline rewrite)

Proves `Linking.Operation` for BOTH:
1. **`operation_getTag_call`**: a direct `.call i` to the emitted helper
   `ResidentRuntime.getTagFunction` (via `operation_helper`);
2. **`operation_getTag_inline`**: the actual call-site inline rewrite
   `ResidentRuntime.getTagCallSiteBody` emitted by `ResidentLinker` (fast path
   for tagged immediates and ordinary constructors, falling back to `.call i`
   for promoted tags, using 2 caller scratch locals in `z.extra`).

Neither theorem requires `Header.ExactWords` (`SameMemory.canonical`) — only
`memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem`,
`clear : ∀ {a b}, R a b → R (clearFailure a) b`, and `ReadFault R ends getTagFn`.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentArrayReads
open Fir.Wasm.Emit.ResidentRuntime
open private offset equalsConst loadFlags requireFlag
  promotedTagBody heapKindBody alignedHeapBody checkedHeapBody immediateBody
  inlineGetTagObjectLocal inlineGetTagResultLocal getTagCallSiteBody
  from Fir.Wasm.Emit.ResidentRuntime

/-! ## 1. Adapted body & WP proof for `getTagFunction` -/

private def getTagProgram : Wasm.Program := [
  .localGet 0, .const 1, .and,
  .iff 0 0
    [.localGet 0, .const 1, .shrU, .extendUI32, .localSet 1]
    [.localGet 0, .const 0, .eq,
      .iff 0 0
        [.unreachable]
        [.localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .const 0, .eq,
          .iff 0 0
            [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
              .const liveFlag, .and, .const liveFlag, .eq,
              .iff 0 0
                [.localGet 0, .load32 (UInt32.ofNat headerKindOffset),
                  .const ObjectKind.constructor.code, .eq,
                  .iff 0 0
                    [.localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
                      .extendUI32, .localSet 1]
                    [.localGet 0, .load32 (UInt32.ofNat headerKindOffset),
                      .const ObjectKind.natural.code, .eq,
                      .iff 0 0
                        [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                          .const persistentFlag, .and, .const persistentFlag, .eq,
                          .iff 0 0
                            [.localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
                              .const promotedTagMarker, .eq,
                              .iff 0 0
                                [.localGet 0, .load64 (UInt32.ofNat headerBytes), .localSet 1]
                                [.unreachable]]
                            [.unreachable]]
                        [.unreachable]]]
                [.unreachable]]
            [.unreachable]]],
  .localGet 1,
  .ret]

set_option maxRecDepth 8000 in
private theorem getTagFunction_body_adapted {sm : Fir.Wasm.Module} :
    FirTalos.instructions sm getTagFunction [] getTagFunction.body = .ok getTagProgram := by
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.uint64)]
      objectParam = some 0 := by decide
  have hRes : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.uint64)]
      resultLocal = some 1 := by decide
  simp [getTagFunction, getTagProgram, immediateBody, checkedHeapBody, alignedHeapBody,
    heapKindBody, promotedTagBody, requireFlag, loadFlags, equalsConst, offset,
    FirTalos.instructions, FirTalos.instruction, hObj, hRes, List.cons_append, List.nil_append,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Running the emitted `getTagFunction` returns the exact `readTag` 64-bit tag
without modifying linear memory (requires NO `Header.ExactWords`). -/
theorem getTag_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Wasm.Function} {i : Nat}
    {s : MemoryState} {b : Store Unit} {bits : UInt32} {tag : UInt64} {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (adapted : FirTalos.function sm getTagFunction = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (hRead : readTag s (Word32.ofUInt32 bits) = .ok tag) :
    TerminatesWith {} n i b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i64 tag :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body = getTagProgram ++ FirTalos.functionTerminal sm getTagFunction :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted getTagFunction_body_adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i64 0] := by rw [localsEq]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq]; rfl
  have hFinish : ∀ (t : UInt64),
      FirTalos.Correctness.FunctionBodyPost g (.i32 bits :: tail)
        (fun final values => final = b ∧ values = .i64 t :: tail)
        (.Return b [.i64 t]) := by
    intro t
    simp [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams, hParams]
  have hTailRet : ∀ (t : UInt64), t = tag →
      Wasm.wp n (.localGet 1 :: .ret :: FirTalos.functionTerminal sm getTagFunction)
        (FirTalos.Correctness.FunctionBodyPost g (.i32 bits :: tail)
          (fun final values => final = b ∧ values = .i64 tag :: tail))
        b ⟨[.i32 bits], [.i64 t], []⟩ {} := by
    rintro t rfl
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 1 + 1 by decide,
      Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_ret_cons]
    exact hFinish t
  have hSetRet : ∀ (t : UInt64) (Q : Wasm.Assertion Unit),
      Q (.Fallthrough b ⟨[.i32 bits], [.i64 t], []⟩) →
      Wasm.wp n [.localSet 1] Q b ⟨[.i32 bits], [.i64 0], [.i64 t]⟩ {} := by
    intro t Q hQ
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 1 + 1 by decide,
      Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
    exact hQ
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [getTagProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  unfold readTag at hRead
  cases hCls : (Word32.ofUInt32 bits).classify with
  | sentinel | invalid => rw [hCls] at hRead; cases hRead
  | immediate =>
      rw [hCls] at hRead
      cases hDec : (Word32.ofUInt32 bits).decodeImmediate? with
      | none => simp [hDec, throw, throwThe, MonadExceptOf.throw] at hRead
      | some payload =>
          simp only [hDec, pure, Except.pure, Except.ok.injEq] at hRead
          subst tag
          have hImm := immediateWord_checks hCls hDec
          apply Wasm.wp_iff_cons rfl
          rw [UInt32.and_comm, hImm.1, ite_eq_left (by decide)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
            Wasm.wp_shrU_cons, Wasm.wp_extendUI32_cons]
          have hImmVal : UInt64.ofNat (bits >>> (1 % 32)).toNat = UInt64.ofNat payload := by
            rw [show (1 % 32 : UInt32) = 1 from rfl, ← UInt32.toNat_toUInt64, hImm.2]
            apply UInt64.toNat_inj.mp
            simp
          rw [hImmVal]
          apply hSetRet _ _
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hTailRet _ rfl
  | heap =>
      rw [hCls] at hRead
      cases hHdr : s.readLiveHeader (Word32.ofUInt32 bits) with
      | error e => rw [hHdr] at hRead; cases hRead
      | ok hdr =>
          rw [hHdr] at hRead
          simp only [liftMemory, bind, Except.bind] at hRead
          have hChecks := heapWord_checks hCls
          have hLiveMem := liveHeaderMem_of_readLiveHeader memRel hHdr
          have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          rw [hWordEq] at hLiveMem
          obtain ⟨fl, hFlRead, hFlLive, hFlPers⟩ := hLiveMem.flags
          have hBnd := hLiveMem.bound
          have hFlOff : (UInt32.ofNat headerFlagsOffset).toNat = 4 := rfl
          have hKdOff : (UInt32.ofNat headerKindOffset).toNat = 0 := rfl
          have hA0Off : (UInt32.ofNat headerAux0Offset).toNat = 16 := rfl
          have hHdrOff : (UInt32.ofNat headerBytes).toNat = headerBytes := rfl
          apply Wasm.wp_iff_cons rfl
          rw [UInt32.and_comm, hChecks.1, ite_eq_right (by decide)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
            Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right hChecks.2.1, ite_eq_right (by decide)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
            Wasm.wp_and_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [UInt32.and_comm, hChecks.2.2, ite_eq_left rfl, ite_eq_left (by decide)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
          rw [ite_eq_right (by rw [hFlOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
            hFlRead]
          simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [UInt32.and_comm, hFlLive, ite_eq_left rfl, ite_eq_left (by decide)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
          rw [ite_eq_right (by rw [hKdOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
            hLiveMem.kind]
          simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
          cases hKind : hdr.kind with
          | constructor =>
              have hCtorEq : (ObjectKind.constructor == ObjectKind.constructor) = true := rfl
              simp only [hKind, hCtorEq, ↓reduceIte, pure, Except.pure,
                Except.ok.injEq] at hRead
              subst tag
              apply Wasm.wp_iff_cons rfl
              rw [ite_eq_left rfl, ite_eq_left (by decide)]
              simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
              rw [ite_eq_right (by rw [hA0Off]; unfold headerBytes wasmPageBytes at hBnd; omega),
                hLiveMem.aux0]
              simp only [Wasm.wp_extendUI32_cons]
              apply hSetRet _ _
              simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
              simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hTailRet _ rfl
          | natural =>
              have hNotCtor : (ObjectKind.natural == ObjectKind.constructor) = false := rfl
              have hNatBeq : (ObjectKind.natural == ObjectKind.natural) = true := rfl
              simp only [hKind, hNotCtor, Bool.false_eq_true, ↓reduceIte, hNatBeq,
                Bool.true_and] at hRead
              cases hPers : hdr.persistent with
              | false => simp [hPers, throw, throwThe, MonadExceptOf.throw] at hRead
              | true =>
                  cases hAux0B : (hdr.aux0 == promotedTagMarker) with
                  | false => simp [hPers, hAux0B, throw, throwThe, MonadExceptOf.throw] at hRead
                  | true =>
                      have hAux0 : hdr.aux0 = promotedTagMarker := beq_iff_eq.mp hAux0B
                      simp only [hPers, hAux0B, Bool.and_self, ↓reduceIte] at hRead
                      have hTagRd : s.memory.readUInt64
                          ((Word32.ofUInt32 bits).value + headerBytes) = .ok tag := by
                        cases hRd : s.memory.readUInt64
                            ((Word32.ofUInt32 bits).value + headerBytes) with
                        | error e => rw [hRd] at hRead; cases hRead
                        | ok t0 => rw [hRd] at hRead; cases hRead; rfl
                      have hProm := promotedTag_read64 memRel hTagRd
                      rw [hWordEq] at hProm
                      apply Wasm.wp_iff_cons rfl
                      have hNeCtor : ObjectKind.natural.code ≠ ObjectKind.constructor.code := by
                        decide
                      rw [ite_eq_right hNeCtor, ite_eq_right (by decide)]
                      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                        Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
                      rw [ite_eq_right (by rw [hKdOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
                        hLiveMem.kind, hKind]
                      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
                      apply Wasm.wp_iff_cons rfl
                      rw [ite_eq_left trivial, ite_eq_left (by decide)]
                      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                        Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
                      rw [ite_eq_right (by rw [hFlOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
                        hFlRead]
                      simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
                      apply Wasm.wp_iff_cons rfl
                      rw [UInt32.and_comm, hFlPers.mpr hPers, ite_eq_left rfl, ite_eq_left (by decide)]
                      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                        Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
                      rw [ite_eq_right (by rw [hA0Off]; unfold headerBytes wasmPageBytes at hBnd; omega),
                        hLiveMem.aux0, hAux0]
                      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
                      apply Wasm.wp_iff_cons rfl
                      rw [ite_eq_left trivial, ite_eq_left (by decide)]
                      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                        Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load64_cons]
                      have hPBnd := hProm.1
                      rw [ite_eq_right (by rw [hHdrOff]; unfold wasmPageBytes at hPBnd; omega),
                        hProm.2]
                      apply hSetRet _ _
                      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
                      simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hTailRet _ rfl
          | closure | boxed | string | byteArray | integer | «opaque» | freed =>
              have hNe1 : (hdr.kind == ObjectKind.constructor) = false := by rw [hKind]; rfl
              have hNe2 : (hdr.kind == ObjectKind.natural) = false := by rw [hKind]; rfl
              simp [hNe1, hNe2, throw, throwThe, MonadExceptOf.throw] at hRead

/-! ## 2. `Linking.Operation` for direct `.call i` to `getTagFunction` -/

/-- `ResidentRuntime.getTagFunction` implements `.getTag` as a `Linking.Operation`
for direct helper calls `[.call i]` (no `Header.ExactWords` required). -/
theorem operation_getTag_call {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends getTagFn)
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm getTagFunction = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some getTagFn) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change getTagStep a args = _ at ran
  unfold getTagStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      split at ran
      · next tag hRead =>
          cases ran
          have hRuns := getTag_runs (n := n) (g := g) (i := i) (tail := tail)
            (memory rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hRead
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
          subst st
          refine ⟨out, b, hRun, ?_, clear rel⟩
          simp [hOut, resultsLen]
      · cases ran
  all_goals cases ran

/-! ## 3. Adapted call-site inline rewrite & `operation_getTag_inline` -/

/-- Exact Talos `Wasm.Program` produced by adapting `ResidentRuntime.getTagCallSiteBody`
after rewriting `.call (.runtime .getTag)` to `.call (.declaration getTagName)` at
caller scratch locals `objIdx` and `resIdx` and helper index `i`. -/
def getTagInlineProgram (objIdx resIdx i : Nat) : Wasm.Program := [
  .localSet objIdx,
  .localGet objIdx,
  .const 1,
  .and,
  .iff 0 0
    [.localGet objIdx, .const 1, .shrU, .extendUI32, .localSet resIdx]
    [.localGet objIdx, .load32 (UInt32.ofNat headerKindOffset),
      .const ObjectKind.constructor.code, .eq,
      .iff 0 0
        [.localGet objIdx, .load32 (UInt32.ofNat headerAux0Offset),
          .extendUI32, .localSet resIdx]
        [.localGet objIdx, .call i, .localSet resIdx]],
  .localGet resIdx]

/-- Adapting the linker-rewritten `getTagCallSiteBody` yields `getTagInlineProgram`. -/
theorem getTagCallSiteBody_adapted {sm : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {objIdx resIdx i : Nat}
    (hObj : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineGetTagObjectLocal =
      some objIdx)
    (hRes : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineGetTagResultLocal =
      some resIdx)
    (hCall : FirTalos.callIndex? sm (.declaration getTagName) = some i) :
    FirTalos.instructions sm fn labels
      (getTagCallSiteBody.map fun inst => match inst with
        | .ifElse t e =>
            .ifElse t (e.map fun inst' => match inst' with
              | .ifElse t' e' =>
                  .ifElse t' (e'.map fun inst'' => match inst'' with
                    | .call (.runtime .getTag) => .call (.declaration getTagName)
                    | x => x)
              | x => x)
        | x => x) = .ok (getTagInlineProgram objIdx resIdx i) := by
  simp [getTagCallSiteBody, getTagInlineProgram, offset,
    FirTalos.instructions, FirTalos.instruction, hObj, hRes, hCall,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem walk_atomic {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b : Store Unit} {l1 l2 : Locals} {inst : Wasm.Instruction} {rest : Program}
    {frames : List StructuredWasmFrame} {depth : Nat}
    (hAtom : IsEmittedAtomicInstruction inst)
    (hExec : execOne 1 n b l1 inst {} = .Fallthrough b l2) :
    Walk n (Quiet view depth b) (Quiet view depth b)
      ⟨b, .running l1 (inst :: rest), frames⟩
      ⟨b, .running l2 rest, frames⟩ :=
  .one (.atomic hAtom hExec)

private theorem set?_withValues {t t' : Locals} {idx : Nat} {v : Value} (vs : List Value)
    (h : t.set? idx v = some t') :
    ({ t with values := vs }).set? idx v = some { t' with values := vs } := by
  cases t with
  | mk ps ls _ =>
      simp only [Locals.set?] at h ⊢
      split at h
      · next h1 => cases h; simp [h1]
      · next h1 =>
          split at h
          · next h2 => cases h; simp [h1, h2]
          · cases h

private theorem walk_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b : Store Unit} {s1 s2 s3 : StructuredWasmState Unit} {depth : Nat}
    (hStep : StructuredWasmStep n {} s1 s2) (hStore : s2.store = b)
    (hRest : Walk n (Quiet view depth b) (Quiet view depth b) s2 s3) :
    Walk n (Quiet view depth b) (Quiet view depth b) s1 s3 :=
  .before hStep (.inr (by rw [hStore])) hRest

private theorem walk_call_same {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b : Store Unit} {s : Locals} {vs' : List Value} {i N : Nat}
    {rest : Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : Emitted n)
    (hRun : run N n i b s.values {} = .Success vs' b) :
    Walk n (Quiet view (Binary.Endless.callDepth frames) b)
      (Quiet view (Binary.Endless.callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b, .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨count, path⟩ := run_steps (s := s) (rest := []) (frames := []) emitted hRun
  generalize e :
    (⟨b, .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have hStoreY : y.store = b := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tailPath =>
      cases first with
      | atomic atom => exact atom.elim
      | importedCall imp' => rw [closed] at imp'; simp at imp'
      | enterCall none' found' =>
          have hLift := lift_path tailPath (by rw [← e]) rest frames
            (old := Quiet view (Binary.Endless.callDepth frames) b)
            (new := Quiet view (Binary.Endless.callDepth frames) b)
            (fun w hw => .inl hw) (fs := []) rfl
          rw [hStoreY] at hLift
          exact .before (.enterCall none' found') (.inl (by simp [Binary.Endless.callDepth])) hLift

/-- **`Linking.Operation` for the actual `ResidentRuntime.getTagCallSiteBody` inline rewrite!**
Covers EVERY input where `getTagFn` succeeds (immediates on the inline fast path,
live constructors on the inline fast path, and promoted tags via the fallback `.call i`
to `getTagFunction`) using caller scratch locals `objIdx` and `resIdx`
(`z.own ≤ ... < z.own + z.extra`, no `Header.ExactWords` required). -/
theorem operation_getTag_inline {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i objIdx resIdx : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends getTagFn)
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm getTagFunction = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 1)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some getTagFn)
    (hObjGe : z.own ≤ objIdx) (hObjLt : objIdx < z.own + z.extra)
    (hResGe : z.own ≤ resIdx) (hResLt : resIdx < z.own + z.extra) :
    Operation m n env R view full ends z k (getTagInlineProgram objIdx resIdx i) where
  returns {a a' b s s' t fuel} rel more done := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
        rw [execOne_call_eq] at done
        split at done
        · next vs' st ran =>
            cases done
            simp only [run, imported, host] at ran
            split at ran
            · next out st0 invoked =>
                cases ran
                change getTagStep a (s.values.take imp.params.length).reverse = _ at invoked
                cases hVals : s.values with
                | nil =>
                    simp [hVals, getTagStep, trap] at invoked
                | cons v0 tail =>
                    have hTake : (v0 :: tail).take imp.params.length = [v0] := by
                      rw [paramsLen]; rfl
                    have hDrop : (v0 :: tail).drop imp.params.length = tail := by
                      rw [paramsLen]; rfl
                    rw [hVals, hTake, List.reverse_singleton] at invoked
                    unfold getTagStep at invoked
                    dsimp only at invoked
                    cases v0 with
                    | i32 bits =>
                        simp only [clearFailure] at invoked
                        cases hRead : readTag a.host.runtime.heap (Word32.ofUInt32 bits) with
                        | error _ => simp [hRead, trap] at invoked
                        | ok tag =>
                            simp only [hRead, HostResult.Return.injEq] at invoked
                            obtain ⟨rfl, rfl⟩ := invoked
                            have hResTake : ([.i64 tag] : List Value).take imp.results.length = [.i64 tag] := by
                              rw [resultsLen]; rfl
                            have hTVals : t.values = .i32 bits :: tail := by
                              rw [more.values, hVals]
                            obtain ⟨t1, hSetObj, hGetObj1, _, hMore1⟩ :=
                              more.setExtra (idx := objIdx) (v := .i32 bits) hObjGe hObjLt
                            obtain ⟨t2, hSetRes, hGetRes2, _, hMore2⟩ :=
                              hMore1.setExtra (idx := resIdx) (v := .i64 tag) hResGe hResLt
                            have hGetObj1' (vs : List Value) :
                                ({ t1 with values := vs }).get objIdx = some (.i32 bits) := by
                              simpa [Locals.get] using hGetObj1
                            have hSetResPush :
                                ({ t1 with values := .i64 tag :: tail }).set? resIdx (.i64 tag) =
                                  some { t2 with values := .i64 tag :: tail } :=
                              set?_withValues (.i64 tag :: tail) hSetRes
                            have hGetRes2' (vs : List Value) :
                                ({ t2 with values := vs }).get resIdx = some (.i64 tag) := by
                              simpa [Locals.get] using hGetRes2
                            refine .inl ⟨b, { t2 with values := .i64 tag :: tail }, clear rel, ?_, ?_⟩
                            · rw [hResTake, hDrop]
                              exact hMore2.withValues (.i64 tag :: tail)
                            · intro rest frames
                              have hStepSetObj :
                                  execOne 1 n b t (.localSet objIdx) {} =
                                    .Fallthrough b { t1 with values := tail } := by
                                rw [execOne.eq_def]; dsimp only; rw [hTVals]; dsimp only; rw [hSetObj]
                              have hStepGetObj (vs : List Value) :
                                  execOne 1 n b { t1 with values := vs } (.localGet objIdx) {} =
                                    .Fallthrough b { t1 with values := .i32 bits :: vs } := by
                                rw [execOne.eq_def]; dsimp only; rw [hGetObj1']
                              have hStepConst (c : UInt32) (vs : List Value) :
                                  execOne 1 n b { t1 with values := vs } (.const c) {} =
                                    .Fallthrough b { t1 with values := .i32 c :: vs } := by
                                rw [execOne.eq_def]
                              have hStepAnd (c1 c2 : UInt32) (vs : List Value) :
                                  execOne 1 n b { t1 with values := .i32 c1 :: .i32 c2 :: vs } .and {} =
                                    .Fallthrough b { t1 with values := .i32 (c2 &&& c1) :: vs } := by
                                rw [execOne.eq_def]; dsimp only; rw [UInt32.and_comm]
                              have hStepSetRes :
                                  execOne 1 n b { t1 with values := .i64 tag :: tail } (.localSet resIdx) {} =
                                    .Fallthrough b { t2 with values := tail } := by
                                rw [execOne.eq_def]; dsimp only; rw [hSetResPush]
                              have hStepGetRes :
                                  execOne 1 n b { t2 with values := tail } (.localGet resIdx) {} =
                                    .Fallthrough b { t2 with values := .i64 tag :: tail } := by
                                rw [execOne.eq_def]; dsimp only; rw [hGetRes2']
                              have hAfterOuterIf :
                                  Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                                    (Quiet view (Binary.Endless.callDepth frames) b)
                                    ⟨b, .running { t2 with values := tail } [],
                                      .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                                    ⟨b, .running { t2 with values := .i64 tag :: tail } rest, frames⟩ := by
                                apply walk_step .leaveLabel rfl
                                simpa using walk_atomic (view := view) (depth := Binary.Endless.callDepth frames)
                                  (by trivial) hStepGetRes
                              simp only [getTagInlineProgram, List.cons_append, List.nil_append]
                              apply walk_step (.atomic (by trivial) hStepSetObj) rfl
                              apply walk_step (.atomic (by trivial) (hStepGetObj tail)) rfl
                              apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 bits :: tail))) rfl
                              apply walk_step (.atomic (by trivial) (hStepAnd 1 bits tail)) rfl
                              have hReadCopy := hRead
                              unfold readTag at hReadCopy
                              cases hCls : (Word32.ofUInt32 bits).classify with
                              | sentinel | invalid => rw [hCls] at hReadCopy; cases hReadCopy
                              | immediate =>
                                  rw [hCls] at hReadCopy
                                  cases hDec : (Word32.ofUInt32 bits).decodeImmediate? with
                                  | none => simp [hDec, throw, throwThe, MonadExceptOf.throw] at hReadCopy
                                  | some payload =>
                                      simp only [hDec, pure, Except.pure, Except.ok.injEq] at hReadCopy
                                      have hImm := immediateWord_checks hCls hDec
                                      rw [hImm.1]
                                      apply walk_step (.enterIffThen (by decide)) rfl
                                      simp only [List.drop_zero]
                                      apply walk_step (.atomic (by trivial) (hStepGetObj tail)) rfl
                                      apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 bits :: tail))) rfl
                                      have hShr : execOne 1 n b
                                          { t1 with values := .i32 1 :: .i32 bits :: tail } .shrU {} =
                                          .Fallthrough b { t1 with values := .i32 (bits >>> 1) :: tail } := by
                                        rw [execOne.eq_def]; rfl
                                      apply walk_step (.atomic (by trivial) hShr) rfl
                                      have hImmVal : UInt64.ofNat (bits >>> (1 % 32)).toNat = tag := by
                                        rw [← hReadCopy, show (1 % 32 : UInt32) = 1 from rfl,
                                          ← UInt32.toNat_toUInt64, hImm.2]
                                        apply UInt64.toNat_inj.mp
                                        simp
                                      have hExt : execOne 1 n b
                                          { t1 with values := .i32 (bits >>> 1) :: tail } .extendUI32 {} =
                                          .Fallthrough b { t1 with values := .i64 tag :: tail } := by
                                        rw [execOne.eq_def]; dsimp only
                                        rw [show (bits >>> 1) = (bits >>> (1 % 32)) from rfl, hImmVal]
                                      apply walk_step (.atomic (by trivial) hExt) rfl
                                      apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                                      exact hAfterOuterIf
                              | heap =>
                                  rw [hCls] at hReadCopy
                                  cases hHdr : a.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) with
                                  | error e => rw [hHdr] at hReadCopy; cases hReadCopy
                                  | ok hdr =>
                                      rw [hHdr] at hReadCopy
                                      simp only [liftMemory, bind, Except.bind] at hReadCopy
                                      have hChecks := heapWord_checks hCls
                                      have hLiveMem := liveHeaderMem_of_readLiveHeader (memory rel) hHdr
                                      have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
                                        simp [Word32.ofUInt32]
                                      rw [hWordEq] at hLiveMem
                                      have hBnd := hLiveMem.bound
                                      have hKdOff : (UInt32.ofNat headerKindOffset).toNat = 0 := rfl
                                      have hA0Off : (UInt32.ofNat headerAux0Offset).toNat = 16 := rfl
                                      rw [hChecks.1]
                                      apply walk_step .enterIffElse rfl
                                      simp only [List.drop_zero]
                                      apply walk_step (.atomic (by trivial) (hStepGetObj tail)) rfl
                                      have hLoadKind : execOne 1 n b
                                          { t1 with values := .i32 bits :: tail }
                                          (.load32 (UInt32.ofNat headerKindOffset)) {} =
                                          .Fallthrough b { t1 with values := .i32 hdr.kind.code :: tail } := by
                                        rw [execOne.eq_def]
                                        simp only [hKdOff, Nat.add_zero]
                                        rw [ite_eq_right (by unfold headerBytes wasmPageBytes at hBnd; omega)]
                                        simpa [headerKindOffset] using congrArg
                                          (fun w => Continuation.Fallthrough b { t1 with values := .i32 w :: tail })
                                          hLiveMem.kind
                                      apply walk_step (.atomic (by trivial) hLoadKind) rfl
                                      apply walk_step (.atomic (by trivial)
                                        (hStepConst ObjectKind.constructor.code (.i32 hdr.kind.code :: tail))) rfl
                                      have hEqStep : execOne 1 n b
                                          { t1 with values := (.i32 ObjectKind.constructor.code :: .i32 hdr.kind.code :: tail) }
                                          .eq {} =
                                          .Fallthrough b { t1 with values :=
                                              (.i32 (if hdr.kind.code = ObjectKind.constructor.code then 1 else 0) :: tail) } := by
                                        rw [execOne.eq_def]
                                      apply walk_step (.atomic (by trivial) hEqStep) rfl
                                      have hAfterInnerIf :
                                          Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                                            (Quiet view (Binary.Endless.callDepth frames) b)
                                            ⟨b, .running { t2 with values := tail } [],
                                              .label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                                            ⟨b, .running { t2 with values := .i64 tag :: tail } rest, frames⟩ := by
                                        apply walk_step .leaveLabel rfl
                                        simpa using hAfterOuterIf
                                      cases hKind : hdr.kind with
                                      | constructor =>
                                          have hCtorEq : (ObjectKind.constructor == ObjectKind.constructor) = true := rfl
                                          simp only [hKind, hCtorEq, ↓reduceIte,
                                            pure, Except.pure, Except.ok.injEq] at hReadCopy
                                          rw [ite_eq_left rfl]
                                          apply walk_step (.enterIffThen (by decide)) rfl
                                          simp only [List.drop_zero]
                                          apply walk_step (.atomic (by trivial) (hStepGetObj tail)) rfl
                                          have hLoadA0 : execOne 1 n b
                                              { t1 with values := .i32 bits :: tail }
                                              (.load32 (UInt32.ofNat headerAux0Offset)) {} =
                                              .Fallthrough b { t1 with values := .i32 hdr.aux0 :: tail } := by
                                            rw [execOne.eq_def]
                                            simp only [hA0Off]
                                            rw [ite_eq_right (by unfold headerBytes wasmPageBytes at hBnd; omega)]
                                            simpa [headerAux0Offset] using congrArg
                                              (fun w => Continuation.Fallthrough b { t1 with values := .i32 w :: tail })
                                              hLiveMem.aux0
                                          apply walk_step (.atomic (by trivial) hLoadA0) rfl
                                          have hExt : execOne 1 n b
                                              { t1 with values := .i32 hdr.aux0 :: tail } .extendUI32 {} =
                                              .Fallthrough b { t1 with values := .i64 tag :: tail } := by
                                            rw [execOne.eq_def]; dsimp only; rw [hReadCopy]
                                          apply walk_step (.atomic (by trivial) hExt) rfl
                                          apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                                          exact hAfterInnerIf
                                      | natural =>
                                          have hNeCtor : ObjectKind.natural.code ≠ ObjectKind.constructor.code := by
                                            decide
                                          rw [ite_eq_right hNeCtor]
                                          apply walk_step .enterIffElse rfl
                                          simp only [List.drop_zero]
                                          apply walk_step (.atomic (by trivial) (hStepGetObj tail)) rfl
                                          have hRuns := getTag_runs (n := n) (g := g) (i := i) (tail := tail)
                                            (memory rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hRead
                                          obtain ⟨N, hRuns⟩ := hRuns
                                          obtain ⟨out, st', hRun, hSt', hOut⟩ := hRuns N (Nat.le_refl _)
                                          subst st'
                                          rw [hOut] at hRun
                                          have hCallWalk := walk_call_same
                                            (view := view) (s := { t1 with values := .i32 bits :: tail })
                                            (rest := [.localSet resIdx])
                                            (frames := .label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames)
                                            closed emitted hRun
                                          refine Walk.trans_same hCallWalk (.inr rfl) ?_
                                          apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                                          exact hAfterInnerIf
                                      | closure | boxed | string | byteArray | integer | «opaque» | freed =>
                                          have hNe1 : (hdr.kind == ObjectKind.constructor) = false := by rw [hKind]; rfl
                                          have hNe2 : (hdr.kind == ObjectKind.natural) = false := by rw [hKind]; rfl
                                          simp [hNe1, hNe2, throw, throwThe, MonadExceptOf.throw] at hReadCopy
                    | _ => simp [trap] at invoked
            all_goals cases ran
        all_goals cases done
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
        rw [execOne_call_eq] at done
        split at done
        · cases done
        · next st msg' ran =>
            cases done
            simp only [run, imported, host] at ran
            split at ran
            · cases ran
            · next st0 msg0 invoked =>
                cases ran
                exact absurd ended (fault rel invoked)
            · cases ran
        · cases done
        · cases done
        · cases done

end FirTalos.Linking
