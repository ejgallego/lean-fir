module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentRuntime
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.ResidentArrayReads
import all Fir.Wasm.Emit.ResidentRuntime

/-!
# `isShared` as an operation of the linking theorem

Proves `Linking.Operation` for the emitted resident helper
`ResidentRuntime.isSharedFunction` over every store relation `R` with
`memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem`,
`clear : ∀ {a b}, R a b → R (clearFailure a) b`, and `ReadFault R ends isSharedFn`
(does NOT require `Header.ExactWords` / `SameMemory.canonical`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentArrayReads
open Fir.Wasm.Emit.ResidentRuntime
open private equalsConst loadFlags requireFlag setShared refCountSharingBody sharingHeaderBody
  isSharedAlignedHeapBody isSharedHeapBody
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (offset)

/-! ## Adapted body of `isSharedFunction` -/

private def isSharedProgram : Wasm.Program := [
  .localGet 0,
  .const 1,
  .and,
  .iff 0 0
    [.const 1, .localSet 1]
    [.localGet 0, .const 0, .eq,
      .iff 0 0
        [.unreachable]
        [.localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .const 0, .eq,
          .iff 0 0
            [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
              .const liveFlag, .and, .const liveFlag, .eq,
              .iff 0 0
                [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                  .const persistentFlag, .and, .const persistentFlag, .eq,
                  .iff 0 0
                    [.const 1, .localSet 1]
                    [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
                      .const 1, .eq,
                      .iff 0 0 [.const 0, .localSet 1] [.const 1, .localSet 1]]]
                [.unreachable]]
            [.unreachable]]],
  .localGet 1,
  .ret]

set_option maxRecDepth 4000 in
private theorem isSharedFunction_body_adapted {sm : Fir.Wasm.Module} :
    FirTalos.instructions sm isSharedFunction [] isSharedFunction.body = .ok isSharedProgram := by
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (sharedLocal, AbiKind.uint8)]
      objectParam = some 0 := by simp [FirTalos.findFVar?]
  have hSh : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (sharedLocal, AbiKind.uint8)]
      sharedLocal = some 1 := by simp [FirTalos.findFVar?, objectParam, sharedLocal]
  simp [isSharedFunction, isSharedProgram, setShared, isSharedHeapBody, isSharedAlignedHeapBody,
    sharingHeaderBody, refCountSharingBody, requireFlag, loadFlags, equalsConst, offset,
    FirTalos.instructions, FirTalos.instruction, hObj, hSh, List.cons_append, List.nil_append,
    Bind.bind, Except.bind, pure, Except.pure]

/-! ## Weakest-precondition proof for `isSharedFunction` -/

/-- Running the emitted `isSharedFunction` returns the exact `readIsShared` bit
without modifying linear memory (requires NO `Header.ExactWords`). -/
theorem isShared_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Wasm.Function} {i : Nat}
    {s : MemoryState} {b : Store Unit} {bits : UInt32} {shared : UInt8} {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (adapted : FirTalos.function sm isSharedFunction = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (hRead : readIsShared s (Word32.ofUInt32 bits) = .ok shared) :
    TerminatesWith {} n i b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat shared.toNat) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body = isSharedProgram ++ FirTalos.functionTerminal sm isSharedFunction :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted isSharedFunction_body_adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq]; rfl
  have hFinish : ∀ (res : UInt32), res = UInt32.ofNat shared.toNat →
      FirTalos.Correctness.FunctionBodyPost g (.i32 bits :: tail)
        (fun final values => final = b ∧ values = .i32 (UInt32.ofNat shared.toNat) :: tail)
        (.Return b [.i32 res]) := by
    rintro res rfl
    simp [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams, hParams]
  have hSetRet : ∀ (res : UInt32) (Q : Wasm.Assertion Unit),
      Q (.Fallthrough b ⟨[.i32 bits], [.i32 res], []⟩) →
      Wasm.wp n [.const res, .localSet 1] Q b ⟨[.i32 bits], [.i32 0], []⟩ {} := by
    intro res Q hQ
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
      List.length_singleton, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte,
      show (1 : Nat) < 1 + 1 by decide, Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
    exact hQ
  have hTailRet : ∀ (res : UInt32), res = UInt32.ofNat shared.toNat →
      Wasm.wp n (.localGet 1 :: .ret :: FirTalos.functionTerminal sm isSharedFunction)
        (FirTalos.Correctness.FunctionBodyPost g (.i32 bits :: tail)
          (fun final values => final = b ∧ values = .i32 (UInt32.ofNat shared.toNat) :: tail))
        b ⟨[.i32 bits], [.i32 res], []⟩ {} := by
    intro res hEq
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 1 + 1 by decide,
      Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_ret_cons]
    exact hFinish res hEq
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [isSharedProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  unfold readIsShared at hRead
  cases hCls : (Word32.ofUInt32 bits).classify with
  | sentinel | invalid => rw [hCls] at hRead; cases hRead
  | immediate =>
      rw [hCls] at hRead
      simp only [pure, Except.pure, Except.ok.injEq] at hRead
      subst shared
      have hOdd : bits &&& 1 = 1 := by
        have hDec : (Word32.ofUInt32 bits).decodeImmediate? = some (bits.toNat / 2) := by
          unfold Word32.decodeImmediate?; rw [hCls]; rfl
        exact (immediateWord_checks hCls hDec).1
      apply Wasm.wp_iff_cons rfl
      rw [UInt32.and_comm, hOdd, ite_eq_left (by decide)]
      apply hSetRet 1 _
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hTailRet 1 rfl
  | heap =>
      rw [hCls] at hRead
      cases hHdr : s.readLiveHeader (Word32.ofUInt32 bits) with
      | error e => rw [hHdr] at hRead; cases hRead
      | ok hdr =>
          rw [hHdr] at hRead
          simp only [liftMemory, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRead
          have hChecks := heapWord_checks hCls
          have hLiveMem := liveHeaderMem_of_readLiveHeader memRel hHdr
          have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
            simp [Word32.ofUInt32]
          rw [hWordEq] at hLiveMem
          obtain ⟨fl, hFlRead, hFlLive, hFlPers⟩ := hLiveMem.flags
          have hBnd := hLiveMem.bound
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
          have hFlOff : (UInt32.ofNat headerFlagsOffset).toNat = 4 := rfl
          have hRcOff : (UInt32.ofNat headerRefCountOffset).toNat = 8 := rfl
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
          rw [ite_eq_right (by rw [hFlOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
            hFlRead]
          simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [UInt32.and_comm, hFlLive, ite_eq_left rfl, ite_eq_left (by decide)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
          rw [ite_eq_right (by rw [hFlOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
            hFlRead]
          simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          cases hPers : hdr.persistent with
          | true =>
              simp only [hPers, Bool.true_or, ↓reduceIte] at hRead
              subst shared
              rw [UInt32.and_comm, hFlPers.mpr hPers, ite_eq_left rfl, ite_eq_left (by decide)]
              apply hSetRet 1 _
              simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
              simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hTailRet 1 rfl
          | false =>
              have hPBitNe : fl &&& persistentFlag ≠ persistentFlag := by
                intro hEq; have := hFlPers.mp hEq; rw [hPers] at this; cases this
              rw [UInt32.and_comm, ite_eq_right hPBitNe, ite_eq_right (by decide)]
              simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
              rw [ite_eq_right (by rw [hRcOff]; unfold headerBytes wasmPageBytes at hBnd; omega),
                hLiveMem.refCount]
              simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
              apply Wasm.wp_iff_cons rfl
              by_cases hRc1 : hdr.refCount = 1
              · simp only [hPers, Bool.false_or, hRc1, bne_self_eq_false, Bool.false_eq_true,
                  ↓reduceIte] at hRead
                subst shared
                rw [ite_eq_left hRc1, ite_eq_left (by decide)]
                apply hSetRet 0 _
                simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
                simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hTailRet 0 rfl
              · have hBne1 : (hdr.refCount != 1) = true := bne_iff_ne.mpr hRc1
                simp only [hPers, Bool.false_or, hBne1, ↓reduceIte] at hRead
                subst shared
                rw [ite_eq_right hRc1, ite_eq_right (by decide)]
                apply hSetRet 1 _
                simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
                simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get] using hTailRet 1 rfl

/-! ## `Linking.Operation` for `isShared` -/

/-- `ResidentRuntime.isSharedFunction` implements `.isShared` as a `Linking.Operation`
over every store relation `R` with `memory`, `clear`, and `ReadFault R ends isSharedFn`
(no `Header.ExactWords` required). -/
theorem operation_isShared {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends isSharedFn)
    (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm isSharedFunction = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some isSharedFn) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change isSharedStep a args = _ at ran
  unfold isSharedStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      split at ran
      · next shared hRead =>
          cases ran
          have hRuns := isShared_runs (n := n) (g := g) (i := i) (tail := tail)
            (memory rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hRead
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
          subst st
          refine ⟨out, b, hRun, ?_, clear rel⟩
          simp [hOut, resultsLen]
      · cases ran
  all_goals cases ran

end FirTalos.Linking
