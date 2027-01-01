module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentRuntime
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.ResidentArrayReads
import all Fir.Wasm.Emit.ResidentRuntime

/-!
# `objectProj` as an operation of the linking theorem

Proves `Linking.Operation` for the emitted resident helper
`ResidentRuntime.objectProjectionFunction index result` over every store
relation `R` with `memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem`,
`clear : ∀ {a b}, R a b → R (clearFailure a) b`, and `ReadFault R ends (objectProjFn index)`
(does NOT require `Header.ExactWords` / `SameMemory.canonical`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentArrayReads
open Fir.Wasm.Emit.ResidentRuntime
open private equalsConst loadFlags requireFlag checkedProjectionOffset
  liveConstructorProjectionBody projectionHeapBody objectProjectionSuffix?
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (objectProjectionFunction usizeProjectionFunction)
open Fir.Wasm.Emit.ResidentRuntime (offset)

/-! ## Adapted body of `objectProjectionFunction` -/

private def objectProjProgram (fieldOffset : UInt32) : Wasm.Program := [
  .localGet 0, .const 0, .eq,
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
                [.localGet 0, .load32 fieldOffset, .localSet 1]
                [.unreachable]]
            [.unreachable]]
        [.unreachable]],
  .localGet 1,
  .ret]

private theorem objectProjFunction_fields {index : Nat} {result : AbiKind} {f : Fir.Wasm.Function}
    (emitted : objectProjectionFunction index result = .ok f) :
    headerBytes + objectSlotBytes * index < UInt32.size ∧
    (result = .object ∨ result = .tagged ∨ result = .tobject ∨ result = .erased) ∧
    f.params = #[(objectParam, .tobject)] ∧
    f.results = #[result] ∧
    f.locals = #[(resultLocal, result)] ∧
    f.body = projectionHeapBody
      [.localGet objectParam, .i32Load result (UInt32.ofNat (headerBytes + objectSlotBytes * index)),
        .localSet resultLocal] ++ [.localGet resultLocal, .ret] := by
  unfold objectProjectionFunction at emitted
  cases hName : readProjectionName? (.objectProj index result) with
  | none => simp [hName, throw, throwThe, MonadExceptOf.throw] at emitted
  | some name =>
      have hRes : result = .object ∨ result = .tagged ∨ result = .tobject ∨ result = .erased := by
        cases result <;> simp [readProjectionName?, objectProjectionSuffix?] at hName <;> simp
      simp only [hName] at emitted
      unfold checkedProjectionOffset at emitted
      split at emitted
      · next hLt =>
          simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
          subst f
          exact ⟨hLt, hRes, rfl, rfl, rfl, rfl⟩
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted

set_option maxRecDepth 4000 in
private theorem objectProjFunction_body_adapted {sm : Fir.Wasm.Module}
    {index : Nat} {result : AbiKind} {f : Fir.Wasm.Function}
    (emitted : objectProjectionFunction index result = .ok f) :
    FirTalos.instructions sm f [] f.body =
      .ok (objectProjProgram (UInt32.ofNat (headerBytes + objectSlotBytes * index))) := by
  obtain ⟨_, hResKind, hP, hR, hL, hB⟩ := objectProjFunction_fields emitted
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, result)]
      objectParam = some 0 := by rcases hResKind with rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?]
  have hRes : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, result)]
      resultLocal = some 1 := by rcases hResKind with rfl | rfl | rfl | rfl <;> simp [FirTalos.findFVar?, objectParam, resultLocal]
  rw [hB]
  simp [objectProjProgram, projectionHeapBody, liveConstructorProjectionBody,
    requireFlag, loadFlags, equalsConst, offset, hP, hL,
    FirTalos.instructions, FirTalos.instruction, hObj, hRes, List.cons_append, List.nil_append,
    Bind.bind, Except.bind, pure, Except.pure]

/-! ## Weakest-precondition proof for `objectProjectionFunction` -/

/-- Running the emitted `objectProjectionFunction index result` returns the exact
`readObjectField` word without modifying linear memory (requires NO `Header.ExactWords`). -/
theorem objectProj_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {index : Nat} {result : AbiKind} {f : Fir.Wasm.Function} {g : Wasm.Function} {i : Nat}
    {s : MemoryState} {b : Store Unit} {bits : UInt32} {field : Word32} {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : objectProjectionFunction index result = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (hRead : readObjectField s (Word32.ofUInt32 bits) index = .ok field) :
    TerminatesWith {} n i b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat field.value) :: tail) := by
  obtain ⟨hOffLt, hResKind, hP, hR, hL, _⟩ := objectProjFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body =
      objectProjProgram (UInt32.ofNat (headerBytes + objectSlotBytes * index)) ++
        FirTalos.functionTerminal sm f :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted (objectProjFunction_body_adapted emitted)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i32 0] := by
    rw [localsEq, hL]
    rcases hResKind with rfl | rfl | rfl | rfl <;> rfl
  have hResults : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  have hFinish :
      FirTalos.Correctness.FunctionBodyPost g (.i32 bits :: tail)
        (fun final values => final = b ∧ values = .i32 (UInt32.ofNat field.value) :: tail)
        (.Return b [.i32 (UInt32.ofNat field.value)]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams, hParams]
  -- Unpack `readObjectField`
  unfold readObjectField readConstructorHeader at hRead
  cases hCls : (Word32.ofUInt32 bits).classify with
  | immediate | sentinel | invalid =>
      simp [hCls, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRead
  | heap =>
      simp only [hCls, ↓reduceIte, Bind.bind, Except.bind] at hRead
      cases hHdr : s.readLiveHeader (Word32.ofUInt32 bits) with
      | error e => rw [hHdr] at hRead; cases hRead
      | ok hdr =>
          rw [hHdr] at hRead
          simp only [liftMemory] at hRead
          cases hKind : hdr.kind with
          | closure | boxed | string | natural | integer | byteArray | «opaque» | freed =>
              have hNe : (hdr.kind == ObjectKind.constructor) = false := by rw [hKind]; rfl
              simp [hNe, throw, throwThe, MonadExceptOf.throw] at hRead
          | constructor =>
              have hCtorEq : (ObjectKind.constructor == ObjectKind.constructor) = true := rfl
              simp only [hKind, hCtorEq, ↓reduceIte, pure, Except.pure] at hRead
              by_cases hIdx : index < hdr.aux1.toNat
              · simp only [hIdx, ↓reduceIte] at hRead
                have hFieldRd : s.memory.readWord32
                    ((Word32.ofUInt32 bits).value + headerBytes + objectSlotBytes * index) =
                    .ok field := by
                  cases hRd : s.memory.readWord32
                      ((Word32.ofUInt32 bits).value + headerBytes + target.semanticSlotBytes * index) with
                  | error e => rw [hRd] at hRead; cases hRead
                  | ok w =>
                      rw [hRd] at hRead; cases hRead
                      exact hRd
                have hChecks := heapWord_checks hCls
                have hLiveMem := liveHeaderMem_of_readLiveHeader memRel hHdr
                have hFieldMem := objectField_read32 memRel hFieldRd
                have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
                  simp [Word32.ofUInt32]
                rw [hWordEq] at hLiveMem hFieldMem
                obtain ⟨fl, hFlRead, hFlLive, _⟩ := hLiveMem.flags
                have hBnd := hLiveMem.bound
                have hFlOff : (UInt32.ofNat headerFlagsOffset).toNat = 4 := rfl
                have hKdOff : (UInt32.ofNat headerKindOffset).toNat = 0 := rfl
                have hFieldOffNat :
                    (UInt32.ofNat (headerBytes + objectSlotBytes * index)).toNat =
                      headerBytes + objectSlotBytes * index :=
                  UInt32.toNat_ofNat_of_lt' hOffLt
                rw [hBody]
                simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
                  List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
                  List.nil_append]
                simp only [objectProjProgram, List.cons_append, List.nil_append,
                  Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                  ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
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
                  hLiveMem.kind, hKind]
                simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
                apply Wasm.wp_iff_cons rfl
                rw [ite_eq_left trivial, ite_eq_left (by decide)]
                simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                  Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
                have hFBnd := hFieldMem.1
                rw [ite_eq_right (by rw [hFieldOffNat]; unfold wasmPageBytes at hFBnd; omega),
                  hFieldMem.2]
                simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
                  Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 1 + 1 by decide,
                  Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
                simp only [List.getElem?_cons_zero, Wasm.wp_ret_cons]
                exact hFinish
              · simp [hIdx, throw, throwThe, MonadExceptOf.throw] at hRead

/-! ## `Linking.Operation` for `objectProj` -/

/-- `ResidentRuntime.objectProjectionFunction index result` implements
`.objectProj index result` as a `Linking.Operation` over every store relation `R`
with `memory`, `clear`, and `ReadFault R ends (objectProjFn index)`
(no `Header.ExactWords` required). -/
theorem operation_objectProj {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i index : Nat} {result : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends (objectProjFn index))
    (closed : n.imports = []) (emitted : Emitted n)
    (function : objectProjectionFunction index result = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (objectProjFn index)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change objectProjStep index a args = _ at ran
  unfold objectProjStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      split at ran
      · next field hRead =>
          cases ran
          have hRuns := objectProj_runs (n := n) (f := f) (g := g) (i := i) (tail := tail)
            (memory rel) function adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hRead
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
          subst st
          refine ⟨out, b, hRun, ?_, clear rel⟩
          simp [hOut, resultsLen]
      · cases ran
  all_goals cases ran

/-! ## `usizeProj` (`ResidentRuntime.usizeProjectionFunction`) -/

private theorem usizeProjFunction_fields {index : Nat} {f : Fir.Wasm.Function}
    (emitted : usizeProjectionFunction index = .ok f) :
    headerBytes + objectSlotBytes * index < UInt32.size ∧
    f.params = #[(objectParam, .tobject)] ∧
    f.results = #[.usize] ∧
    f.locals = #[(resultLocal, .usize)] ∧
    f.body = projectionHeapBody
      [.localGet objectParam, .i32Load .usize (UInt32.ofNat (headerBytes + objectSlotBytes * index)),
        .localSet resultLocal] ++ [.localGet resultLocal, .ret] := by
  unfold usizeProjectionFunction at emitted
  cases hName : readProjectionName? (.usizeProj index) with
  | none => simp [hName, throw, throwThe, MonadExceptOf.throw] at emitted
  | some name =>
      simp only [hName] at emitted
      unfold checkedProjectionOffset at emitted
      split at emitted
      · next hLt =>
          simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
          subst f
          exact ⟨hLt, rfl, rfl, rfl, rfl⟩
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted

set_option maxRecDepth 4000 in
private theorem usizeProjFunction_body_adapted {sm : Fir.Wasm.Module}
    {index : Nat} {f : Fir.Wasm.Function}
    (emitted : usizeProjectionFunction index = .ok f) :
    FirTalos.instructions sm f [] f.body =
      .ok (objectProjProgram (UInt32.ofNat (headerBytes + objectSlotBytes * index))) := by
  obtain ⟨_, hP, _, hL, hB⟩ := usizeProjFunction_fields emitted
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.usize)]
      objectParam = some 0 := by simp [FirTalos.findFVar?]
  have hRes : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (resultLocal, AbiKind.usize)]
      resultLocal = some 1 := by simp [FirTalos.findFVar?, objectParam, resultLocal]
  rw [hB]
  simp [objectProjProgram, projectionHeapBody, liveConstructorProjectionBody,
    requireFlag, loadFlags, equalsConst, offset, hP, hL,
    FirTalos.instructions, FirTalos.instruction, hObj, hRes, List.cons_append, List.nil_append,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Running the emitted `usizeProjectionFunction index` returns the exact
`readUSizeSlot` word without modifying linear memory (requires NO `Header.ExactWords`). -/
theorem usizeProj_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {index : Nat} {f : Fir.Wasm.Function} {g : Wasm.Function} {i : Nat}
    {s : MemoryState} {b : Store Unit} {bits value : UInt32} {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : usizeProjectionFunction index = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (hRead : readUSizeSlot s (Word32.ofUInt32 bits) index = .ok value) :
    TerminatesWith {} n i b (.i32 bits :: tail)
      (fun final values => final = b ∧ values = .i32 value :: tail) := by
  obtain ⟨hOffLt, hP, hR, hL, _⟩ := usizeProjFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body =
      objectProjProgram (UInt32.ofNat (headerBytes + objectSlotBytes * index)) ++
        FirTalos.functionTerminal sm f :=
    ResidentPrimitives.adaptedFunction_body_of_exact adapted (usizeProjFunction_body_adapted emitted)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  have hFinish :
      FirTalos.Correctness.FunctionBodyPost g (.i32 bits :: tail)
        (fun final values => final = b ∧ values = .i32 value :: tail)
        (.Return b [.i32 value]) := by
    simp [FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams, hParams]
  unfold readUSizeSlot readUSizeField readConstructorHeader at hRead
  cases hCls : (Word32.ofUInt32 bits).classify with
  | immediate | sentinel | invalid =>
      simp [hCls, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRead
  | heap =>
      simp only [hCls, ↓reduceIte, Bind.bind, Except.bind] at hRead
      cases hHdr : s.readLiveHeader (Word32.ofUInt32 bits) with
      | error e => rw [hHdr] at hRead; cases hRead
      | ok hdr =>
          rw [hHdr] at hRead
          simp only [liftMemory] at hRead
          cases hKind : hdr.kind with
          | closure | boxed | string | natural | integer | byteArray | «opaque» | freed =>
              have hNe : (hdr.kind == ObjectKind.constructor) = false := by rw [hKind]; rfl
              simp [hNe, throw, throwThe, MonadExceptOf.throw] at hRead
          | constructor =>
              have hCtorEq : (ObjectKind.constructor == ObjectKind.constructor) = true := rfl
              simp only [hKind, hCtorEq, ↓reduceIte, pure, Except.pure] at hRead
              by_cases hSlot : hdr.aux1.toNat ≤ index ∧ index < hdr.aux1.toNat + hdr.aux2.toNat
              · have hSub : index - hdr.aux1.toNat < hdr.aux2.toNat := by omega
                have hAddSub : hdr.aux1.toNat + (index - hdr.aux1.toNat) = index := by omega
                simp only [hSlot.1, hSlot.2, hSub, decide_true, Bool.and_self, ↓reduceIte,
                  hAddSub] at hRead
                have hFieldRd : s.memory.readWord32
                    ((Word32.ofUInt32 bits).value + headerBytes + objectSlotBytes * index) =
                    .ok (Word32.ofUInt32 value) := by
                  cases hRd : s.memory.readUInt32
                      ((Word32.ofUInt32 bits).value + headerBytes + target.semanticSlotBytes * index) with
                  | error e => rw [hRd] at hRead; simp [liftMemory] at hRead
                  | ok v =>
                      rw [hRd] at hRead; simp [liftMemory] at hRead; subst v
                      have hReadU32 : s.memory.readUInt32
                          (bits.toNat + headerBytes + 4 * index) = .ok value := by
                        simpa [Word32.ofUInt32, objectSlotBytes, target] using hRd
                      have hWord : Word32.ofNat? value.toNat = some (Word32.ofUInt32 value) := by
                        simp [Word32.ofNat?, Word32.ofUInt32, wordModulus, value.toNat_lt]
                      change s.memory.readWord32
                          (bits.toNat + headerBytes + 4 * index) = .ok (Word32.ofUInt32 value)
                      unfold LinearMemory.readWord32
                      rw [hReadU32]
                      simp only [Bind.bind, Except.bind]
                      rw [hWord]
                      rfl
                have hChecks := heapWord_checks hCls
                have hLiveMem := liveHeaderMem_of_readLiveHeader memRel hHdr
                have hFieldMem := objectField_read32 memRel hFieldRd
                have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
                  simp [Word32.ofUInt32]
                have hValEq : UInt32.ofNat (Word32.ofUInt32 value).value = value := by
                  simp [Word32.ofUInt32]
                rw [hWordEq] at hLiveMem hFieldMem
                rw [hValEq] at hFieldMem
                obtain ⟨fl, hFlRead, hFlLive, _⟩ := hLiveMem.flags
                have hBnd := hLiveMem.bound
                have hFlOff : (UInt32.ofNat headerFlagsOffset).toNat = 4 := rfl
                have hKdOff : (UInt32.ofNat headerKindOffset).toNat = 0 := rfl
                have hFieldOffNat :
                    (UInt32.ofNat (headerBytes + objectSlotBytes * index)).toNat =
                      headerBytes + objectSlotBytes * index :=
                  UInt32.toNat_ofNat_of_lt' hOffLt
                rw [hBody]
                simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
                  List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
                  List.nil_append]
                simp only [objectProjProgram, List.cons_append, List.nil_append,
                  Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                  ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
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
                  hLiveMem.kind, hKind]
                simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
                apply Wasm.wp_iff_cons rfl
                rw [ite_eq_left trivial, ite_eq_left (by decide)]
                simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
                  Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
                have hFBnd := hFieldMem.1
                rw [ite_eq_right (by rw [hFieldOffNat]; unfold wasmPageBytes at hFBnd; omega),
                  hFieldMem.2]
                simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
                  Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 1 + 1 by decide,
                  Nat.sub_self, List.set_cons_zero, Wasm.wp_nil]
                simp only [List.getElem?_cons_zero, Wasm.wp_ret_cons]
                exact hFinish
              · have hF : (decide (hdr.aux1.toNat ≤ index) && decide (index < hdr.aux1.toNat + hdr.aux2.toNat)) = false := by
                  by_cases h1 : hdr.aux1.toNat ≤ index
                  · by_cases h2 : index < hdr.aux1.toNat + hdr.aux2.toNat
                    · exact False.elim (hSlot ⟨h1, h2⟩)
                    · simp [h1, h2]
                  · simp [h1]
                simp [hF, throw, throwThe, MonadExceptOf.throw] at hRead

/-- `ResidentRuntime.usizeProjectionFunction index` implements `.usizeProj index` as
a `Linking.Operation` over every store relation `R` with `memory`, `clear`, and
`ReadFault R ends (usizeProjFn index)` (no `Header.ExactWords` required). -/
theorem operation_usizeProj {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i index : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (clear : ∀ {a b}, R a b → R (clearFailure a) b)
    (fault : ReadFault R ends (usizeProjFn index))
    (closed : n.imports = []) (emitted : Emitted n)
    (function : usizeProjectionFunction index = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (usizeProjFn index)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change usizeProjStep index a args = _ at ran
  unfold usizeProjStep at ran
  dsimp only at ran
  split at ran
  · next bits =>
      split at ran
      · next val hRead =>
          cases ran
          have hRuns := usizeProj_runs (n := n) (f := f) (g := g) (i := i) (tail := tail)
            (memory rel) function adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hRead
          obtain ⟨N, hRuns⟩ := hRuns
          refine ⟨N, fun fuel hle => ?_⟩
          obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
          subst st
          refine ⟨out, b, hRun, ?_, clear rel⟩
          simp [hOut, resultsLen]
      · cases ran
  all_goals cases ran

end FirTalos.Linking
