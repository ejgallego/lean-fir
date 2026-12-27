import Batteries.Tactic.OpenPrivate
import FirTalos.HostedDecrement
import Fir.Wasm.Concrete.SpecHeapUpdate

/-!
# Hosted constructor updates and shallow deletion on mixed heaps

Connects `SpecHeapUpdate` (`HeapRel.{oset,uset,sset,setTag}`) and mixed-heap
shallow deletion (`HeapRel.del`) to the concrete hosted host functions
(`objectSetFn`, `usizeSetFn`, `scalarSetFn`, `setTagFn`, `deleteFn`) and
advances `CodeImage` across each update instruction sequence to its
continuation `tail`.
-/

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open private split_program from FirTalos.HostedContinuation
open private atOffset from FirTalos.HostedSegments

/-! ## Mixed-heap shallow delete and heap-charge preservation -/

/-- Shallow deletion on a mixed heap: `.erased` at word zero is a no-op, and
an exclusive live heap cell is marked dead without disturbing any other live
object (constructors, closures, strings, naturals, integers, arrays, etc.). -/
theorem heapRel_del
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {s : MemoryState} {m : AddrMap}
    {a : Word32} {v : Spec.Value .bits32}
    (rel : HeapRel tables h s m)
    (obj : SpecObjectRel m a v)
    (step : specDel h v = .ok h') :
    ∃ t, deleteObject s a = .ok t ∧ t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m := by
  cases obj with
  | erased =>
      simp [specDel, pure, Except.pure] at step
      subst h'
      exact ⟨s, deleteObject_zero s, rfl, rel⟩
  | tagged _ _ =>
      simp [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at step
  | heap l _ map heap =>
      unfold specDel Spec.need Spec.ensure at step
      simp only [Spec.Value.loc?, Bind.bind, Except.bind] at step
      cases live : Spec.live h l with
      | error _ => simp [live] at step
      | ok cell =>
          obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
          simp only [live] at step
          cases hObj : cell.object with
          | ctor c =>
              simp only [hObj] at step
              cases excl : cell.exclusive with
              | false => simp [excl] at step
              | true =>
                  simp only [excl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
                  subst h'
                  obtain ⟨hdr, read, _, _, body⟩ := rel.at_live atCell alive map
                  have notPromoted : hdr.isPromotedTag = false := body.not_promoted read
                  have neZero : (a == Word32.zero) = false := by
                    have nz : a.value ≠ 0 := by
                      intro hz
                      simp [Word32.classify, hz] at heap
                    change (a.value == 0) = false
                    simp [nz]
                  obtain ⟨t, write, cursor, postRel⟩ := rel.update_header atCell alive map read
                    (next := { cell with rc := 0, live := false }) (new := hdr.forRelease)
                    (fun impossible => by cases impossible)
                  have sameCell : { cell with object := .ctor c, rc := 0, live := false } =
                      { cell with rc := 0, live := false } := by
                    cases cell; simp only at hObj; subst hObj; rfl
                  refine ⟨t, ?_, cursor, by rw [sameCell]; exact postRel⟩
                  unfold deleteObject
                  simp only [neZero, Bool.false_eq_true, ↓reduceIte, heap,
                    Bind.bind, Except.bind, liftMemory, read, notPromoted]
                  exact write
          | _ => simp [hObj] at step

theorem heapBytes_modifyCtor
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    (preserve : ∀ c c', f c = .ok c' →
      c'.objectFields.size = c.objectFields.size ∧
      c'.usizeFields.size = c.usizeFields.size ∧
      c'.scalarBytes.size = c.scalarBytes.size)
    (step : Spec.modifyCtor h v f = .ok h') :
    heapBytes h' = heapBytes h := by
  obtain ⟨l, cell, k, k', _, atCell, _, _, objEq, run, rfl⟩ := spec_modifyCtor_decompose step
  obtain ⟨hObj, hUsize, hScalar⟩ := preserve k k' run
  have sameBytes : objectBytes (Spec.HeapObject.ctor k') = objectBytes cell.object := by
    rw [objEq]
    simp [objectBytes, hObj, hUsize, hScalar]
  exact heapBytes_setIfInBounds_of_same_objectBytes atCell sameBytes

private theorem ctor_write_sizes
    {c c' : Spec.Constructor .bits32} {slot off : Nat} {sv : Spec.ScalarValue .bits32}
    (ok : c.write slot off sv = .ok c') :
    c'.objectFields.size = c.objectFields.size ∧
    c'.usizeFields.size = c.usizeFields.size ∧
    c'.scalarBytes.size = c.scalarBytes.size := by
  unfold Spec.Constructor.write at ok
  cases hw : c.width slot off sv.type with
  | error _ => simp [hw, bind, Except.bind] at ok
  | ok n =>
      simp only [hw, bind, Except.bind, pure, Except.pure] at ok
      have hLoop : ∀ (xs : List Nat) (arr res : Array (Option UInt8)),
          (forIn xs arr (fun i bytes =>
            (Except.ok (ForInStep.yield
              (bytes.setIfInBounds (off + i) (some (UInt8.ofNat (sv.bits / 256 ^ i))))) :
              Spec.Exec (ForInStep (Array (Option UInt8)))))) = .ok res →
          res.size = arr.size := by
        intro xs
        induction xs with
        | nil =>
            intro arr res h
            cases h; rfl
        | cons x xs ih =>
            intro arr res h
            simp only [List.forIn_cons, bind, Except.bind] at h
            exact (ih _ _ h).trans (by simp)
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
      split at ok
      · cases ok
      · rename_i res hFor
        cases ok
        exact ⟨rfl, rfl, hLoop _ _ _ hFor⟩

theorem heapBytes_del
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (step : specDel h v = .ok h') :
    heapBytes h' = heapBytes h := by
  cases v with
  | erased =>
      simp [specDel, pure, Except.pure] at step
      subst h'; rfl
  | scalar _ =>
      simp [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at step
  | object ref =>
      cases ref with
      | tagged _ _ =>
          simp [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at step
      | heap l =>
          unfold specDel Spec.need Spec.ensure at step
          simp only [Spec.Value.loc?, Bind.bind, Except.bind] at step
          cases live : Spec.live h l with
          | error _ => simp [live] at step
          | ok cell =>
              obtain ⟨atCell, _⟩ := spec_live_iff.mp live
              simp only [live] at step
              cases hObj : cell.object with
              | ctor c =>
                  simp only [hObj] at step
                  cases excl : cell.exclusive with
                  | false => simp [excl] at step
                  | true =>
                      simp only [excl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
                      subst h'
                      exact heapBytes_setIfInBounds_of_same_objectBytes atCell
                        (congrArg objectBytes hObj.symm)
              | _ => simp [hObj] at step

/-! ## Host invocation lemmas on mixed heaps -/

theorem objectSetStep_of_blocks
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v x : Spec.Value .bits32} {a w : Word32}
    {i : Nat} {fieldKind : AbiKind}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (field : SpecObjectRel m w x)
    (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    ∃ mem,
      (objectSetFn i fieldKind).invoke initial
          [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofNat w.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      (HeapRel tables h' mem m ∧ ∀ {blocks : ReleasedBlockIndex},
        Free blocks h initial.host.runtime.heap m → Free blocks h' mem m) := by
  obtain ⟨mem, ok, cursor, postRel, headers, free, numbers⟩ := heap.oset val field step
  refine ⟨mem, ?_, cursor, postRel, fun old => ⟨free old.blocks, headers old.headers, numbers old.numbers⟩⟩
  simp [objectSetFn, objectSetStep, clearFailure, Word32.ofUInt32_ofNat_value,
    ok, replaceHeap]

theorem objectSetStep_of_heapRel
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v x : Spec.Value .bits32} {a w : Word32}
    {i : Nat} {fieldKind : AbiKind}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (field : SpecObjectRel m w x)
    (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    ∃ mem,
      (objectSetFn i fieldKind).invoke initial
          [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofNat w.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m := by
  obtain ⟨mem, ok, cursor, postRel, _⟩ := objectSetStep_of_blocks heap val field step
  exact ⟨mem, ok, cursor, postRel⟩

theorem usizeSetStep_of_blocks
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {slot : Nat} {u : Spec.USizeVal .bits32}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    ∃ mem,
      (usizeSetFn slot).invoke initial
          [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofBitVec u)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      (HeapRel tables h' mem m ∧ ∀ {blocks : ReleasedBlockIndex},
        Free blocks h initial.host.runtime.heap m → Free blocks h' mem m) := by
  obtain ⟨mem, ok, cursor, postRel, headers, free, numbers⟩ := heap.uset val u step
  refine ⟨mem, ?_, cursor, postRel, fun old => ⟨free old.blocks, headers old.headers, numbers old.numbers⟩⟩
  simp [usizeSetFn, usizeSetStep, clearFailure, Word32.ofUInt32_ofNat_value,
    ok, replaceHeap]

theorem usizeSetStep_of_heapRel
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {slot : Nat} {u : Spec.USizeVal .bits32}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    ∃ mem,
      (usizeSetFn slot).invoke initial
          [.i32 (UInt32.ofNat a.value), .i32 (UInt32.ofBitVec u)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m := by
  obtain ⟨mem, ok, cursor, postRel, _⟩ := usizeSetStep_of_blocks heap val step
  exact ⟨mem, ok, cursor, postRel⟩

theorem scalarSetStep_of_blocks
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {cv : ConcreteValue} {sv : Spec.ScalarValue .bits32}
    {slot off : Nat}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (scalar : SpecValueRel m cv (.scalar sv))
    (step : Spec.modifyCtor h v (·.write slot off sv) = .ok h') :
    ∃ mem,
      (scalarSetFn slot off (scalarKind sv.type).abiKind).invoke initial
          [.i32 (UInt32.ofNat a.value), physicalOfLane cv.toLaneValue] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      (HeapRel tables h' mem m ∧ ∀ {blocks : ReleasedBlockIndex},
        Free blocks h initial.host.runtime.heap m → Free blocks h' mem m) := by
  obtain ⟨mem, ok, cursor, postRel, headers, free, numbers⟩ := heap.sset val scalar step
  refine ⟨mem, ?_, cursor, postRel, fun old => ⟨free old.blocks, headers old.headers, numbers old.numbers⟩⟩
  cases scalar with
  | uint8 n =>
      simp only [writeScalarField, Spec.ScalarValue.type] at ok
      simp only [scalarSetFn, scalarSetStep, clearFailure, Spec.ScalarValue.type,
        scalarKind, BoxedScalarKind.abiKind, ConcreteValue.toLaneValue, physicalOfLane,
        Word32.ofUInt32_ofNat_value, ok, replaceHeap]
  | uint16 n =>
      simp only [writeScalarField, Spec.ScalarValue.type] at ok
      simp only [scalarSetFn, scalarSetStep, clearFailure, Spec.ScalarValue.type,
        scalarKind, BoxedScalarKind.abiKind, ConcreteValue.toLaneValue, physicalOfLane,
        Word32.ofUInt32_ofNat_value, ok, replaceHeap]
  | uint32 n =>
      simp only [writeScalarField, Spec.ScalarValue.type] at ok
      simp only [scalarSetFn, scalarSetStep, clearFailure, Spec.ScalarValue.type,
        scalarKind, BoxedScalarKind.abiKind, ConcreteValue.toLaneValue, physicalOfLane,
        Word32.ofUInt32_ofNat_value, ok, replaceHeap]
  | uint64 n =>
      simp only [writeScalarField, Spec.ScalarValue.type] at ok
      simp only [scalarSetFn, scalarSetStep, clearFailure, Spec.ScalarValue.type,
        scalarKind, BoxedScalarKind.abiKind, ConcreteValue.toLaneValue, physicalOfLane,
        Word32.ofUInt32_ofNat_value, ok, replaceHeap]
  | float32 bits =>
      simp only [writeScalarField, Spec.ScalarValue.type] at ok
      simp only [scalarSetFn, scalarSetStep, clearFailure, Spec.ScalarValue.type,
        scalarKind, BoxedScalarKind.abiKind, ConcreteValue.toLaneValue, physicalOfLane,
        Word32.ofUInt32_ofNat_value, ok, replaceHeap]
  | float bits =>
      simp only [writeScalarField, Spec.ScalarValue.type] at ok
      simp only [scalarSetFn, scalarSetStep, clearFailure, Spec.ScalarValue.type,
        scalarKind, BoxedScalarKind.abiKind, ConcreteValue.toLaneValue, physicalOfLane,
        Word32.ofUInt32_ofNat_value, ok, replaceHeap]
  | usize u =>
      simp [writeScalarField, Spec.ScalarValue.type] at ok

theorem scalarSetStep_of_heapRel
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {cv : ConcreteValue} {sv : Spec.ScalarValue .bits32}
    {slot off : Nat}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (scalar : SpecValueRel m cv (.scalar sv))
    (step : Spec.modifyCtor h v (·.write slot off sv) = .ok h') :
    ∃ mem,
      (scalarSetFn slot off (scalarKind sv.type).abiKind).invoke initial
          [.i32 (UInt32.ofNat a.value), physicalOfLane cv.toLaneValue] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m := by
  obtain ⟨mem, ok, cursor, postRel, _⟩ := scalarSetStep_of_blocks heap val scalar step
  exact ⟨mem, ok, cursor, postRel⟩

theorem setTagStep_of_blocks
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {tag : Nat} (fits : tag < UInt32.size)
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    ∃ mem,
      (setTagFn tag).invoke initial [.i32 (UInt32.ofNat a.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      (HeapRel tables h' mem m ∧ ∀ {blocks : ReleasedBlockIndex},
        Free blocks h initial.host.runtime.heap m → Free blocks h' mem m) := by
  obtain ⟨mem, ok, cursor, postRel, headers, free, numbers⟩ := heap.setTag val fits step
  refine ⟨mem, ?_, cursor, postRel, fun old => ⟨free old.blocks, headers old.headers, numbers old.numbers⟩⟩
  simp [setTagFn, setTagStep, clearFailure, Word32.ofUInt32_ofNat_value,
    ok, replaceHeap]

theorem setTagStep_of_heapRel
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {tag : Nat} (fits : tag < UInt32.size)
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) v)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    ∃ mem,
      (setTagFn tag).invoke initial [.i32 (UInt32.ofNat a.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m := by
  obtain ⟨mem, ok, cursor, postRel, _⟩ := setTagStep_of_blocks fits heap val step
  exact ⟨mem, ok, cursor, postRel⟩

theorem deleteStep_of_objectRel
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (obj : SpecObjectRel m a v)
    (step : specDel h v = .ok h') :
    ∃ mem,
      deleteFn.invoke initial [.i32 (UInt32.ofNat a.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m := by
  obtain ⟨mem, ok, cursor, postRel⟩ := heapRel_del heap obj step
  refine ⟨mem, ?_, cursor, postRel⟩
  simp [deleteFn, deleteStep, clearFailure, Word32.ofUInt32_ofNat_value,
    ok, replaceHeap]

/-! ## Compiler inversions for update instructions -/

theorem compileCode_oset_inv
    {ctx : Fir.Wasm.Context} {x : FVarId} {i : Nat} {arg : LCNF.Arg .impure}
    {tail : LCNF.Code .impure} {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.oset x i arg tail) = .ok code) :
    ∃ fieldCode fieldKind rest,
      compileArg ctx arg = .ok (fieldCode, fieldKind) ∧
      compileCode ctx tail = .ok rest ∧
      code = (.localGet x :: fieldCode ++ [.call (.runtime (.objectSet i fieldKind))]) ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases localResult : findLocalKind? ctx.localKinds x with
  | none =>
      simp [localResult, getLocal, liftCompileResult,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      cases core
  | some objKind =>
      cases argResult : compileArg ctx arg with
      | error e =>
          simp [localResult, argResult, getLocal, liftCompileResult,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          cases core
      | ok p =>
          obtain ⟨fieldCode, fieldKind⟩ := p
          cases restResult : compileCodeCore ctx tail with
          | none =>
              simp [localResult, argResult, restResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          | some r =>
              cases r with
              | error e =>
                  simp [localResult, argResult, restResult, getLocal, liftCompileResult,
                    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
                  cases core
              | ok rest =>
                  simp only [localResult, argResult, restResult, getLocal, liftCompileResult,
                    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                    Pure.pure, ExceptT.pure] at core
                  have eq : (.localGet x :: fieldCode ++
                      [.call (.runtime (.objectSet i fieldKind))]) ++ rest = code := by
                    simpa [List.cons_append, List.append_assoc] using
                      Except.ok.inj (Option.some.inj core)
                  exact ⟨fieldCode, fieldKind, rest, rfl,
                    finishCompileResult_eq_ok_iff.mpr restResult, eq.symm⟩

theorem compileCode_uset_inv
    {ctx : Fir.Wasm.Context} {x : FVarId} {i : Nat} {y : FVarId}
    {tail : LCNF.Code .impure} {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.uset x i y tail) = .ok code) :
    ∃ rest, compileCode ctx tail = .ok rest ∧
      code = [.localGet x, .localGet y, .call (.runtime (.usizeSet i))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases objResult : findLocalKind? ctx.localKinds x with
  | none =>
      simp [objResult, getLocal, liftCompileResult,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      cases core
  | some objKind =>
      cases fieldResult : findLocalKind? ctx.localKinds y with
      | none =>
          simp [objResult, fieldResult, getLocal, liftCompileResult,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          cases core
      | some fieldKind =>
          cases restResult : compileCodeCore ctx tail with
          | none =>
              simp [objResult, fieldResult, restResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          | some r =>
              cases r with
              | error e =>
                  simp [objResult, fieldResult, restResult, getLocal, liftCompileResult,
                    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
                  cases core
              | ok rest =>
                  simp only [objResult, fieldResult, restResult, getLocal, liftCompileResult,
                    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                    Pure.pure, ExceptT.pure] at core
                  have eq : [.localGet x, .localGet y, .call (.runtime (.usizeSet i))] ++ rest = code :=
                    Except.ok.inj (Option.some.inj core)
                  exact ⟨rest, finishCompileResult_eq_ok_iff.mpr restResult, eq.symm⟩

theorem compileCode_sset_inv
    {ctx : Fir.Wasm.Context} {x : FVarId} {width offset : Nat} {y : FVarId}
    {ty : Expr} {tail : LCNF.Code .impure} {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.sset x width offset y ty tail) = .ok code) :
    ∃ fieldKind rest,
      findLocalKind? ctx.localKinds y = some fieldKind ∧
      compileCode ctx tail = .ok rest ∧
      code = [.localGet x, .localGet y, .call (.runtime (.scalarSet width offset fieldKind))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases objResult : findLocalKind? ctx.localKinds x with
  | none =>
      simp [objResult, getLocal, liftCompileResult,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      cases core
  | some objKind =>
      cases fieldResult : findLocalKind? ctx.localKinds y with
      | none =>
          simp [objResult, fieldResult, getLocal, liftCompileResult,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          cases core
      | some fieldKind =>
          cases restResult : compileCodeCore ctx tail with
          | none =>
              simp [objResult, fieldResult, restResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          | some r =>
              cases r with
              | error e =>
                  simp [objResult, fieldResult, restResult, getLocal, liftCompileResult,
                    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
                  cases core
              | ok rest =>
                  simp only [objResult, fieldResult, restResult, getLocal, liftCompileResult,
                    Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                    Pure.pure, ExceptT.pure] at core
                  have eq : [.localGet x, .localGet y,
                      .call (.runtime (.scalarSet width offset fieldKind))] ++ rest = code :=
                    Except.ok.inj (Option.some.inj core)
                  exact ⟨fieldKind, rest, rfl, finishCompileResult_eq_ok_iff.mpr restResult, eq.symm⟩

theorem compileCode_setTag_inv
    {ctx : Fir.Wasm.Context} {x : FVarId} {tag : Nat}
    {tail : LCNF.Code .impure} {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.setTag x tag tail) = .ok code) :
    ∃ rest, compileCode ctx tail = .ok rest ∧
      code = [.localGet x, .call (.runtime (.setTag tag))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases objResult : findLocalKind? ctx.localKinds x with
  | none =>
      simp [objResult, getLocal, liftCompileResult,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      cases core
  | some objKind =>
      cases restResult : compileCodeCore ctx tail with
      | none =>
          simp [objResult, restResult, getLocal, liftCompileResult,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      | some r =>
          cases r with
          | error e =>
              simp [objResult, restResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
              cases core
          | ok rest =>
              simp only [objResult, restResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                Pure.pure, ExceptT.pure] at core
              have eq : [.localGet x, .call (.runtime (.setTag tag))] ++ rest = code :=
                Except.ok.inj (Option.some.inj core)
              exact ⟨rest, finishCompileResult_eq_ok_iff.mpr restResult, eq.symm⟩

theorem compileCode_del_inv
    {ctx : Fir.Wasm.Context} {x : FVarId}
    {tail : LCNF.Code .impure} {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.del x tail) = .ok code) :
    ∃ rest, compileCode ctx tail = .ok rest ∧
      code = [.localGet x, .call (.runtime .delete)] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases objResult : findLocalKind? ctx.localKinds x with
  | none =>
      simp [objResult, getLocal, liftCompileResult,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      cases core
  | some objKind =>
      cases restResult : compileCodeCore ctx tail with
      | none =>
          simp [objResult, restResult, getLocal, liftCompileResult,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
      | some r =>
          cases r with
          | error e =>
              simp [objResult, restResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
              cases core
          | ok rest =>
              simp only [objResult, restResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                Pure.pure, ExceptT.pure] at core
              have eq : [.localGet x, .call (.runtime .delete)] ++ rest = code :=
                Except.ok.inj (Option.some.inj core)
              exact ⟨rest, finishCompileResult_eq_ok_iff.mpr restResult, eq.symm⟩

/-! ## Two-operand void host call execution helper -/

private theorem exec_binary_void_call
    {E R : Type} {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store Host → Array E}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {fn : Fir.Wasm.Function} {labels : LabelContext}
    {op : RuntimeOp} {hf : Wasm.HostFn Host} {x : FVarId}
    {secondInstr : Fir.Wasm.Instruction} {a : Word32} {arg2 : Wasm.Value}
    {initial : Wasm.Store Host} {last : Wasm.Store Host} {ls : Wasm.Locals}
    {first rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (emitted : instructions source fn labels [.localGet x, secondInstr, .call (.runtime op)] = .ok first)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (params : op.signature.params.size = 2)
    (results : op.signature.results.size = 0)
    (load1 : ∀ index, findFVar? (fn.params.toList ++ fn.locals.toList) x = some index →
      ls.get index = some (.i32 (UInt32.ofNat a.value)))
    (exec2 : ∀ instr2, instruction source fn labels secondInstr = .ok instr2 →
      ∀ n nextRest,
        targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env n
          ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
            (instr2 :: nextRest), frames⟩ =
        .inr ⟨initial, .running
          { ls with values := arg2 :: .i32 (UInt32.ofNat a.value) :: ls.values }
          nextRest, frames⟩)
    (invoke : hf.invoke initial [.i32 (UInt32.ofNat a.value), arg2] =
      .Return [] last)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true) :
    let machine := targetStepWithTerminal isAtomic trace terminal classify
      target.wasmModule hosts.env
    let before : StructuredWasmState Host := ⟨initial, .running ls (first ++ rest), frames⟩
    let after : StructuredWasmState Host := ⟨last, .running ls rest, frames⟩
    atTime machine before 3 = .inr after := by
  simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at emitted
  cases found1 : findFVar? (fn.params.toList ++ fn.locals.toList) x with
  | none => simp [found1, throw] at emitted
  | some idx1 =>
      simp only [found1] at emitted
      cases hInstr2 : instruction source fn labels secondInstr with
      | error e => simp [hInstr2] at emitted
      | ok instr2 =>
          simp only [hInstr2] at emitted
          cases called : callIndex? source (.runtime op) with
          | none => simp [called, throw] at emitted
          | some id =>
              simp only [called, Except.ok.injEq] at emitted
              subst first
              have v1 := load1 idx1 found1
              have step1Exec : Wasm.execOne 1 target.wasmModule initial ls (.localGet idx1) hosts.env =
                  .Fallthrough initial { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values } := by
                simp only [Wasm.execOne.eq_def, v1]
              obtain ⟨_, callStep⟩ := return_step (args := [.i32 (UInt32.ofNat a.value), arg2])
                (results := []) isAtomic trace terminal classify adapted resolved called selected
                params results invoke ls ls.values rest frames
              intro machine before after
              have s1 : machine 0 before =
                  .inr ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
                    (instr2 :: .call id :: rest), frames⟩ := by
                simp only [machine, before, List.cons_append, List.nil_append,
                  targetStepWithTerminal, getAtomic idx1, ↓reduceIte, step1Exec]
              have s2 : machine 1
                  ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
                    (instr2 :: .call id :: rest), frames⟩ =
                  .inr ⟨initial, .running
                    { ls with values := arg2 :: .i32 (UInt32.ofNat a.value) :: ls.values }
                    (.call id :: rest), frames⟩ :=
                exec2 instr2 hInstr2 1 (.call id :: rest)
              have s3 : machine 2
                  ⟨initial, .running
                    { ls with values := arg2 :: .i32 (UInt32.ofNat a.value) :: ls.values }
                    (.call id :: rest), frames⟩ = .inr after := by
                exact callStep 2
              rw [atTime_succ, atTime_succ, atTime_succ]
              simp only [atTime, s1, s2]
              exact s3

/-! ## Source-step decompositions for updates and delete -/

private theorem source_oset_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {i : Nat} {arg : Spec.Arg} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.oset x i arg tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ objVal fieldVal,
      sc.get x = .ok objVal ∧
      sc.arg arg = .ok fieldVal ∧
      (∀ s, fieldVal ≠ .scalar s) ∧
      Spec.modifyCtor st.rt.heap objVal (fun c => do
        Spec.ensure .cUB (i < c.objectFields.size)
        return { c with objectFields := c.objectFields.setIfInBounds i fieldVal }) =
        .ok next.rt.heap ∧
      next = { st with rt.heap := next.rt.heap, control := .code sc tail } := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, run, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨fieldVal, hArg, run⟩ := Spec.bind_ok run
  cases fieldVal with
  | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at run
  | _ =>
      obtain ⟨objVal, hObj, run⟩ := Spec.bind_ok run
      obtain ⟨heap, hMod, run⟩ := Spec.bind_ok run
      cases run
      exact ⟨objVal, _, hObj, hArg, (fun _ h => by cases h), hMod, rfl⟩

private theorem source_uset_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {i : Nat} {y : FVarId} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.uset x i y tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ objVal u,
      sc.get x = .ok objVal ∧
      sc.get y = .ok (.scalar (.usize u)) ∧
      Spec.modifyCtor st.rt.heap objVal (fun c => do
        let idx ← c.usizeIndex i
        return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) =
        .ok next.rt.heap ∧
      next = { st with rt.heap := next.rt.heap, control := .code sc tail } := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, run, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨yv, hY, run⟩ := Spec.bind_ok run
  cases yv with
  | scalar s =>
      cases s with
      | usize u =>
          obtain ⟨objVal, hObj, run⟩ := Spec.bind_ok run
          obtain ⟨heap, hMod, run⟩ := Spec.bind_ok run
          cases run
          exact ⟨objVal, u, hObj, hY, hMod, rfl⟩
      | _ => simp at run
  | _ => simp at run

private theorem source_sset_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {i off : Nat} {y : FVarId} {ty : Expr} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.sset x i off y ty tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ objVal sv,
      sc.get x = .ok objVal ∧
      sc.get y = .ok (.scalar sv) ∧
      sv.type ≠ .usize ∧
      Spec.modifyCtor st.rt.heap objVal (·.write i off sv) = .ok next.rt.heap ∧
      next = { st with rt.heap := next.rt.heap, control := .code sc tail } := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, run, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨yv, hY, run⟩ := Spec.bind_ok run
  cases yv with
  | scalar sv =>
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      obtain ⟨objVal, hObj, run⟩ := Spec.bind_ok run
      obtain ⟨heap, hMod, run⟩ := Spec.bind_ok run
      cases run
      have notUSize : sv.type ≠ .usize := by
        obtain ⟨_, _, k, k', _, _, _, _, _, hWrite, _⟩ := spec_modifyCtor_decompose hMod
        unfold Spec.Constructor.write at hWrite
        obtain ⟨_, hWidth, _⟩ := Spec.bind_ok hWrite
        unfold Spec.Constructor.width at hWidth
        obtain ⟨_, hEns, _⟩ := Spec.bind_ok hWidth
        have hOk := Spec.ensure_ok hEns
        intro hEq
        rw [hEq] at hOk
        have hFalse : (ScalarType.usize != ScalarType.usize) = false := by decide
        rw [hFalse] at hOk
        simp at hOk
      exact ⟨objVal, sv, hObj, hY, notUSize, hMod, rfl⟩
  | _ => simp at run

private theorem source_setTag_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {tag : Nat} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.setTag x tag tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ objVal,
      tag < UInt32.size ∧
      sc.get x = .ok objVal ∧
      Spec.modifyCtor st.rt.heap objVal (fun c => .ok { c with tag := tag }) = .ok next.rt.heap ∧
      next = { st with rt.heap := next.rt.heap, control := .code sc tail } := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, run, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨_, hTag, run⟩ := Spec.bind_ok run
  have hLe : tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag := by
    simpa using Spec.ensure_ok hTag
  have fits : tag < UInt32.size :=
    Nat.lt_of_le_of_lt hLe (by decide : ObjectLayoutLimits.leanC.maxHeapCtorTag < UInt32.size)
  obtain ⟨objVal, hObj, run⟩ := Spec.bind_ok run
  obtain ⟨heap, hMod, run⟩ := Spec.bind_ok run
  cases run
  exact ⟨objVal, fits, hObj, hMod, rfl⟩

private theorem source_del_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.del x tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ objVal,
      sc.get x = .ok objVal ∧
      (∀ s, objVal ≠ .scalar s) ∧
      specDel st.rt.heap objVal = .ok next.rt.heap ∧
      next = { st with rt.heap := next.rt.heap, control := .code sc tail } := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, run, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨objVal, hObj, run⟩ := Spec.bind_ok run
  cases objVal with
  | erased =>
      cases run
      exact ⟨.erased, hObj, (fun _ h => by cases h), rfl, rfl⟩
  | scalar _ =>
      simp [Spec.need, Spec.Value.loc?, bind, Except.bind] at run
  | object ref =>
      cases ref with
      | tagged _ _ =>
          simp [Spec.need, Spec.Value.loc?, bind, Except.bind] at run
      | heap l =>
          simp only [Spec.need, Spec.Value.loc?, bind, Except.bind] at run
          obtain ⟨c, hLive, run⟩ := Spec.bind_ok run
          cases hObjC : c.object with
          | ctor ctor =>
              simp only [hObjC] at run
              obtain ⟨_, hExcl, run⟩ := Spec.bind_ok run
              cases run
              have hDel : specDel st.rt.heap (.object (.heap l)) =
                  .ok (st.rt.heap.setIfInBounds l { c with rc := 0, live := false }) := by
                unfold specDel
                simp [Spec.need, Spec.Value.loc?, hLive, hObjC, Spec.ensure, Spec.ensure_ok hExcl,
                  bind, Except.bind, pure, Except.pure]
              have sameCell : { c with object := .ctor ctor, rc := 0, live := false } =
                  { c with rc := 0, live := false } := by
                cases c; simp only at hObjC; subst hObjC; rfl
              exact ⟨.object (.heap l), hObj, (fun _ h => by cases h),
                by simpa only [sameCell] using hDel, rfl⟩
          | _ => simp [hObjC] at run

private theorem heapObj_word32_of_modifyCtor
    {m : AddrMap} {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    {c : ConcreteValue}
    (rel : SpecValueRel m c v)
    (step : Spec.modifyCtor h v f = .ok h') :
    ∃ a, c = .word32 a := by
  obtain ⟨_, _, _, _, rfl, _⟩ := spec_modifyCtor_decompose step
  cases rel with
  | heap _ a _ _ => exact ⟨a, rfl⟩

/-! ## `CodeImage` advancement for `.oset`, `.uset`, `.sset`, `.setTag`, and `.del` -/

/-- At any matched code boundary, `.oset x i arg tail` advances the structured
hosted machine in 3 steps (`localGet`, operand load, `call objectSetFn`),
preserving `CodeImage`, `AddrMap`, `LocalImage`, `closureDescriptors`, and
`WithinCharge` on mixed heaps. -/
theorem CodeImage.advance_oset
    {E R : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop} {tables : ClosureTables} {seed : AddrMap}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {x : FVarId} {i : Nat} {arg : Spec.Arg}
    {tail : Spec.Code} {st next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {stack : List Wasm.Value} {outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
    {isAtomic : Wasm.Instruction → Bool}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
    {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc (.oset x i arg tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn .frontier source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ k, isAtomic (.localGet k) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace)
        terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      (fun s => view s.store.host.runtime.trace) (fun s => s.store.host.runtime.world))
    (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => view s.host.runtime.trace) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (CodeImage mod tables seed ctx source fn labels stack outer frames view event)
      next time before,
        advance.segment.last = time + 3 ∧
        (advance.segment.states advance.segment.last).store.host.closureDescriptors =
          before.store.host.closureDescriptors ∧
        next.frames = st.frames ∧
        next.rt.globals = st.rt.globals := by
  obtain ⟨initial, pc, savedFrames⟩ := before
  obtain ⟨trace, world, saved, sc', body, compiled, program, ls, m, state,
    lowered, emitted, runControl, same, seedExt, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨objVal, fieldVal, hObj, hArg, fieldNonScalar, hMod, nextState⟩ :=
    source_oset_step ctrl step
  obtain ⟨fieldCode, fieldKind, restCode, hCompileArg, compiledTail, rfl⟩ :=
    compileCode_oset_inv lowered
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program emitted
  change savedFrames = frames at saved
  change pc = _ at runControl
  subst savedFrames pc
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
  obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
  have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
      ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
    intro idx found'
    cases Option.some.inj (found'.symm.trans found1)
    simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
  have argPrepared : ∃ (w : Word32) (secondInstr : Fir.Wasm.Instruction),
      fieldCode = [secondInstr] ∧
      SpecObjectRel m w fieldVal ∧
      (∀ instr2, instruction source fn labels secondInstr = .ok instr2 →
        ∀ n nextRest,
          targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace) terminal
            (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env n
            ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
              (instr2 :: nextRest), frames⟩ =
          .inr ⟨initial, .running
            { ls with values := Wasm.Value.i32 (UInt32.ofNat w.value) ::
                Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
            nextRest, frames⟩) := by
    cases arg with
    | type _ h => nomatch h
    | erased =>
        simp only [Spec.Scope.arg, Except.ok.injEq] at hArg
        subst fieldVal
        simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hCompileArg
        obtain ⟨rfl, rfl⟩ := hCompileArg
        refine ⟨Word32.zero, .i32Const .erased 0, rfl, .erased, ?_⟩
        intro instr2 hIns n nextRest
        simp only [instruction, pure, Except.pure, Except.ok.injEq] at hIns
        subst instr2
        have execConst : Wasm.execOne 1 target.wasmModule initial
            { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
            (.const 0) hosts.env =
            .Fallthrough initial
              { ls with values := Wasm.Value.i32 (UInt32.ofNat Word32.zero.value) ::
                  Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
          simp [Wasm.execOne.eq_def, Word32.zero]
        simp only [targetStepWithTerminal, constAtomic 0, ↓reduceIte, execConst]
    | fvar y =>
        simp only [Spec.Scope.arg] at hArg
        simp only [compileArg] at hCompileArg
        cases hKind : findLocalKind? ctx.localKinds y with
        | none => simp [hKind] at hCompileArg
        | some fk =>
            simp only [hKind, Except.ok.injEq, Prod.mk.injEq] at hCompileArg
            obtain ⟨rfl, rfl⟩ := hCompileArg
            obtain ⟨cField, localField, relField⟩ := image.reads trivial hArg
            cases cField with
            | word32 w =>
                have objField : SpecObjectRel m w fieldVal :=
                  relField.toObjectRel fieldNonScalar
                obtain ⟨idx2, found2, phys2⟩ := image.physical localField
                refine ⟨w, .localGet y, rfl, objField, ?_⟩
                intro instr2 hIns n nextRest
                simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns
                subst instr2
                have physWord2 : ls.get idx2 = some (.i32 (UInt32.ofNat w.value)) := by
                  simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys2
                have get2 : Wasm.Locals.get
                    { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
                    some (.i32 (UInt32.ofNat w.value)) := physWord2
                have execGet : Wasm.execOne 1 target.wasmModule initial
                    { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
                    (.localGet idx2) hosts.env =
                    .Fallthrough initial
                      { ls with values := Wasm.Value.i32 (UInt32.ofNat w.value) ::
                          Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
                  simp only [Wasm.execOne.eq_def, get2]
                simp only [targetStepWithTerminal, getAtomic idx2, ↓reduceIte, execGet]
            | word64 _ =>
                cases relField with
                | uint64 => exact False.elim (fieldNonScalar _ rfl)
            | float32 _ =>
                cases relField with
                | float32 => exact False.elim (fieldNonScalar _ rfl)
            | float64 _ =>
                cases relField with
                | float => exact False.elim (fieldNonScalar _ rfl)
  obtain ⟨w, secondInstr, rfl, objField, exec2⟩ := argPrepared
  obtain ⟨mem, invoke, cursor, postHeap⟩ :=
    objectSetStep_of_heapRel (fieldKind := fieldKind) heap relObj objField hMod
  have done := exec_binary_void_call (op := .objectSet i fieldKind)
    (hf := objectSetFn i fieldKind) (isAtomic := isAtomic)
    (trace := fun s => view s.host.runtime.trace) (terminal := terminal)
    (classify := classifyHeapTrap (viewEvents view) fallback)
    (rest := last ++ outer) (frames := frames)
    adapted resolved emitFirst rfl rfl rfl load1 exec2 invoke getAtomic
  rw [List.append_assoc]
  have postCharge : WithinCharge mem next.rt.heap := by
    unfold WithinCharge at charge ⊢
    rw [cursor]
    have hBytes := heapBytes_modifyCtor (fun c c' ok => by
      unfold Spec.ensure at ok
      split at ok
      · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
        subst c'; simp
      · simp [bind, Except.bind] at ok) hMod
    rw [hBytes]
    exact charge
  have postImage : CodeImage mod tables seed ctx source fn labels stack outer frames view event
      next ⟨replaceHeap initial mem, .running ls (last ++ outer), frames⟩ := by
    refine ⟨?_, ?_, rfl, sc, tail, restCode, last, ls, m, ?_, compiledTail, emitLast,
      rfl, same, seedExt, postHeap, postCharge, ⟨image⟩⟩
    · rw [nextState]; exact trace
    · rw [nextState]; exact world
    · rw [nextState]
  refine ⟨advanceOfTime law (by decide : 0 < 3) done postImage time, rfl, ?_, ?_, ?_⟩
  · simp only [advanceOfTime, atOffset, Nat.add_sub_cancel_left, done]
    rfl
  · rw [nextState]
  · rw [nextState]

/-- At any matched code boundary, `.uset x i y tail` advances the structured
hosted machine in 3 steps (`localGet`, `localGet`, `call usizeSetFn`),
preserving `CodeImage`, `AddrMap`, `LocalImage`, `closureDescriptors`, and
`WithinCharge` on mixed heaps. -/
theorem CodeImage.advance_uset
    {E R : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop} {tables : ClosureTables} {seed : AddrMap}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {x : FVarId} {i : Nat} {y : FVarId}
    {tail : Spec.Code} {st next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {stack : List Wasm.Value} {outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
    {isAtomic : Wasm.Instruction → Bool}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
    {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc (.uset x i y tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn .frontier source = .ok hosts)
    (getAtomic : ∀ k, isAtomic (.localGet k) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace)
        terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      (fun s => view s.store.host.runtime.trace) (fun s => s.store.host.runtime.world))
    (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => view s.host.runtime.trace) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (CodeImage mod tables seed ctx source fn labels stack outer frames view event)
      next time before,
        advance.segment.last = time + 3 ∧
        (advance.segment.states advance.segment.last).store.host.closureDescriptors =
          before.store.host.closureDescriptors ∧
        next.frames = st.frames ∧
        next.rt.globals = st.rt.globals := by
  obtain ⟨initial, pc, savedFrames⟩ := before
  obtain ⟨trace, world, saved, sc', body, compiled, program, ls, m, state,
    lowered, emitted, runControl, same, seedExt, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨objVal, u, hObj, hY, hMod, nextState⟩ := source_uset_step ctrl step
  obtain ⟨restCode, compiledTail, rfl⟩ := compileCode_uset_inv lowered
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program emitted
  change savedFrames = frames at saved
  change pc = _ at runControl
  subst savedFrames pc
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
  obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
  have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
      ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
    intro idx found'
    cases Option.some.inj (found'.symm.trans found1)
    simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
  obtain ⟨cY, localY, relY⟩ := image.reads trivial hY
  cases relY with
  | usize =>
      obtain ⟨idx2, found2, phys2⟩ := image.physical localY
      have physU : ls.get idx2 = some (.i32 (UInt32.ofBitVec u)) := by
        simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32_value,
          UInt32.ofNat_toNat] using phys2
      have exec2 : ∀ instr2, instruction source fn labels (.localGet y) = .ok instr2 →
          ∀ n nextRest,
            targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace) terminal
              (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env n
              ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
                (instr2 :: nextRest), frames⟩ =
            .inr ⟨initial, .running
              { ls with values := Wasm.Value.i32 (UInt32.ofBitVec u) ::
                  Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
              nextRest, frames⟩ := by
        intro instr2 hIns n nextRest
        simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns
        subst instr2
        have get2 : Wasm.Locals.get
            { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
            some (.i32 (UInt32.ofBitVec u)) := physU
        have execGet : Wasm.execOne 1 target.wasmModule initial
            { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
            (.localGet idx2) hosts.env =
            .Fallthrough initial
              { ls with values := Wasm.Value.i32 (UInt32.ofBitVec u) ::
                  Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
          simp only [Wasm.execOne.eq_def, get2]
        simp only [targetStepWithTerminal, getAtomic idx2, ↓reduceIte, execGet]
      obtain ⟨mem, invoke, cursor, postHeap⟩ := usizeSetStep_of_heapRel heap relObj hMod
      have done := exec_binary_void_call (op := .usizeSet i) (hf := usizeSetFn i)
        (isAtomic := isAtomic) (trace := fun s => view s.host.runtime.trace) (terminal := terminal)
        (classify := classifyHeapTrap (viewEvents view) fallback)
        (rest := last ++ outer) (frames := frames)
        adapted resolved emitFirst rfl rfl rfl load1 exec2 invoke getAtomic
      rw [List.append_assoc]
      have postCharge : WithinCharge mem next.rt.heap := by
        unfold WithinCharge at charge ⊢
        rw [cursor]
        have hBytes := heapBytes_modifyCtor (fun c c' ok => by
          obtain ⟨idx, _, hRet⟩ := Spec.bind_ok ok
          cases hRet
          simp) hMod
        rw [hBytes]
        exact charge
      have postImage : CodeImage mod tables seed ctx source fn labels stack outer frames view event
          next ⟨replaceHeap initial mem, .running ls (last ++ outer), frames⟩ := by
        refine ⟨?_, ?_, rfl, sc, tail, restCode, last, ls, m, ?_, compiledTail, emitLast,
          rfl, same, seedExt, postHeap, postCharge, ⟨image⟩⟩
        · rw [nextState]; exact trace
        · rw [nextState]; exact world
        · rw [nextState]
      refine ⟨advanceOfTime law (by decide : 0 < 3) done postImage time, rfl, ?_, ?_, ?_⟩
      · simp only [advanceOfTime, atOffset, Nat.add_sub_cancel_left, done]
        rfl
      · rw [nextState]
      · rw [nextState]

/-- At any matched code boundary, `.sset x width offset y ty tail` advances the
structured hosted machine in 3 steps (`localGet`, `localGet`, `call scalarSetFn`),
preserving `CodeImage`, `AddrMap`, `LocalImage`, `closureDescriptors`, and
`WithinCharge` on mixed heaps for all 6 packed scalar types (including `float32`
and `float`). -/
theorem CodeImage.advance_sset
    {E R : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop} {tables : ClosureTables} {seed : AddrMap}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {x : FVarId} {width offset : Nat} {y : FVarId}
    {ty : Expr} {tail : Spec.Code} {st next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {stack : List Wasm.Value} {outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
    {isAtomic : Wasm.Instruction → Bool}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
    {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc (.sset x width offset y ty tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (kindAligned : ∀ sv, sc.get y = .ok (.scalar sv) →
      findLocalKind? ctx.localKinds y = some (scalarKind sv.type).abiKind)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn .frontier source = .ok hosts)
    (getAtomic : ∀ k, isAtomic (.localGet k) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace)
        terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      (fun s => view s.store.host.runtime.trace) (fun s => s.store.host.runtime.world))
    (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => view s.host.runtime.trace) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (CodeImage mod tables seed ctx source fn labels stack outer frames view event)
      next time before,
        advance.segment.last = time + 3 ∧
        (advance.segment.states advance.segment.last).store.host.closureDescriptors =
          before.store.host.closureDescriptors ∧
        next.frames = st.frames ∧
        next.rt.globals = st.rt.globals := by
  obtain ⟨initial, pc, savedFrames⟩ := before
  obtain ⟨trace, world, saved, sc', body, compiled, program, ls, m, state,
    lowered, emitted, runControl, same, seedExt, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨objVal, sv, hObj, hY, notUSize, hMod, nextState⟩ := source_sset_step ctrl step
  obtain ⟨fieldKind, restCode, hLocalKind, compiledTail, rfl⟩ := compileCode_sset_inv lowered
  have kindEq : fieldKind = (scalarKind sv.type).abiKind :=
    Option.some.inj (hLocalKind.symm.trans (kindAligned sv hY))
  subst fieldKind
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program emitted
  change savedFrames = frames at saved
  change pc = _ at runControl
  subst savedFrames pc
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
  obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
  have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
      ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
    intro idx found'
    cases Option.some.inj (found'.symm.trans found1)
    simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
  obtain ⟨cY, localY, relY⟩ := image.reads trivial hY
  obtain ⟨idx2, found2, phys2⟩ := image.physical localY
  have exec2 : ∀ instr2, instruction source fn labels (.localGet y) = .ok instr2 →
      ∀ n nextRest,
        targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace) terminal
          (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env n
          ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
            (instr2 :: nextRest), frames⟩ =
        .inr ⟨initial, .running
          { ls with values := physicalOfLane cY.toLaneValue ::
              Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
          nextRest, frames⟩ := by
    intro instr2 hIns n nextRest
    simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns
    subst instr2
    have get2 : Wasm.Locals.get
        { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
        some (physicalOfLane cY.toLaneValue) := phys2
    have execGet : Wasm.execOne 1 target.wasmModule initial
        { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
        (.localGet idx2) hosts.env =
        .Fallthrough initial
          { ls with values := physicalOfLane cY.toLaneValue ::
              Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
      simp only [Wasm.execOne.eq_def, get2]
    simp only [targetStepWithTerminal, getAtomic idx2, ↓reduceIte, execGet]
  have selected : FirTalos.Concrete.hostFn? (.scalarSet width offset (scalarKind sv.type).abiKind) =
      some (scalarSetFn width offset (scalarKind sv.type).abiKind) := by
    cases hTy : sv.type with
    | usize => exact False.elim (notUSize hTy)
    | _ => rfl
  obtain ⟨mem, invoke, cursor, postHeap⟩ := scalarSetStep_of_heapRel heap relObj relY hMod
  have done := exec_binary_void_call (op := .scalarSet width offset (scalarKind sv.type).abiKind)
    (hf := scalarSetFn width offset (scalarKind sv.type).abiKind)
    (isAtomic := isAtomic) (trace := fun s => view s.host.runtime.trace) (terminal := terminal)
    (classify := classifyHeapTrap (viewEvents view) fallback)
    (rest := last ++ outer) (frames := frames)
    adapted resolved emitFirst (selected) rfl rfl load1 exec2 invoke getAtomic
  rw [List.append_assoc]
  have postCharge : WithinCharge mem next.rt.heap := by
    unfold WithinCharge at charge ⊢
    rw [cursor, heapBytes_modifyCtor (fun _ _ ok => ctor_write_sizes ok) hMod]
    exact charge
  have postImage : CodeImage mod tables seed ctx source fn labels stack outer frames view event
      next ⟨replaceHeap initial mem, .running ls (last ++ outer), frames⟩ := by
    refine ⟨?_, ?_, rfl, sc, tail, restCode, last, ls, m, ?_, compiledTail, emitLast,
      rfl, same, seedExt, postHeap, postCharge, ⟨image⟩⟩
    · rw [nextState]; exact trace
    · rw [nextState]; exact world
    · rw [nextState]
  refine ⟨advanceOfTime law (by decide : 0 < 3) done postImage time, rfl, ?_, ?_, ?_⟩
  · simp only [advanceOfTime, atOffset, Nat.add_sub_cancel_left, done]
    rfl
  · rw [nextState]
  · rw [nextState]

/-- At any matched code boundary, `.setTag x tag tail` advances the structured
hosted machine in 2 steps (`localGet`, `call setTagFn`), preserving `CodeImage`,
`AddrMap`, `LocalImage`, `closureDescriptors`, and `WithinCharge` on mixed heaps. -/
theorem CodeImage.advance_setTag
    {E R : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop} {tables : ClosureTables} {seed : AddrMap}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {x : FVarId} {tag : Nat}
    {tail : Spec.Code} {st next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {stack : List Wasm.Value} {outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
    {isAtomic : Wasm.Instruction → Bool}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
    {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc (.setTag x tag tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn .frontier source = .ok hosts)
    (getAtomic : ∀ k, isAtomic (.localGet k) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace)
        terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      (fun s => view s.store.host.runtime.trace) (fun s => s.store.host.runtime.world))
    (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => view s.host.runtime.trace) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (CodeImage mod tables seed ctx source fn labels stack outer frames view event)
      next time before,
        advance.segment.last = time + 2 ∧
        (advance.segment.states advance.segment.last).store.host.closureDescriptors =
          before.store.host.closureDescriptors ∧
        next.frames = st.frames ∧
        next.rt.globals = st.rt.globals := by
  obtain ⟨initial, pc, savedFrames⟩ := before
  obtain ⟨trace, world, saved, sc', body, compiled, program, ls, m, state,
    lowered, emitted, runControl, same, seedExt, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨objVal, fits, hObj, hMod, nextState⟩ := source_setTag_step ctrl step
  obtain ⟨restCode, compiledTail, rfl⟩ := compileCode_setTag_inv lowered
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program emitted
  change savedFrames = frames at saved
  change pc = _ at runControl
  subst savedFrames pc
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
  obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
  have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
      ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
    intro idx found'
    cases Option.some.inj (found'.symm.trans found1)
    simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
  obtain ⟨mem, invoke, cursor, postHeap⟩ := setTagStep_of_heapRel fits heap relObj hMod
  have done := exec_unary_void_call (op := .setTag tag) (hf := setTagFn tag)
    (isAtomic := isAtomic) (trace := fun s => view s.host.runtime.trace) (terminal := terminal)
    (classify := classifyHeapTrap (viewEvents view) fallback)
    (rest := last ++ outer) (frames := frames)
    adapted resolved emitFirst rfl rfl rfl load1 invoke getAtomic
  rw [List.append_assoc]
  have postCharge : WithinCharge mem next.rt.heap := by
    unfold WithinCharge at charge ⊢
    rw [cursor, heapBytes_modifyCtor (fun c c' ok => by cases ok; exact ⟨rfl, rfl, rfl⟩) hMod]
    exact charge
  have postImage : CodeImage mod tables seed ctx source fn labels stack outer frames view event
      next ⟨replaceHeap initial mem, .running ls (last ++ outer), frames⟩ := by
    refine ⟨?_, ?_, rfl, sc, tail, restCode, last, ls, m, ?_, compiledTail, emitLast,
      rfl, same, seedExt, postHeap, postCharge, ⟨image⟩⟩
    · rw [nextState]; exact trace
    · rw [nextState]; exact world
    · rw [nextState]
  refine ⟨advanceOfTime law (by decide : 0 < 2) done postImage time, rfl, ?_, ?_, ?_⟩
  · simp only [advanceOfTime, atOffset, Nat.add_sub_cancel_left, done]
    rfl
  · rw [nextState]
  · rw [nextState]

/-- At any matched code boundary, `.del x tail` advances the structured hosted
machine in 2 steps (`localGet`, `call deleteFn`), preserving `CodeImage`,
`AddrMap`, `LocalImage`, `closureDescriptors`, and `WithinCharge` on mixed heaps. -/
theorem CodeImage.advance_del
    {E R : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop} {tables : ClosureTables} {seed : AddrMap}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {x : FVarId}
    {tail : Spec.Code} {st next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {stack : List Wasm.Value} {outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
    {isAtomic : Wasm.Instruction → Bool}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
    {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc (.del x tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (getAtomic : ∀ k, isAtomic (.localGet k) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace)
        terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      (fun s => view s.store.host.runtime.trace) (fun s => s.store.host.runtime.world))
    (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => view s.host.runtime.trace) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (CodeImage mod tables seed ctx source fn labels stack outer frames view event)
      next time before,
        advance.segment.last = time + 2 ∧
        (advance.segment.states advance.segment.last).store.host.closureDescriptors =
          before.store.host.closureDescriptors ∧
        next.frames = st.frames ∧
        next.rt.globals = st.rt.globals := by
  obtain ⟨initial, pc, savedFrames⟩ := before
  obtain ⟨trace, world, saved, sc', body, compiled, program, ls, m, state,
    lowered, emitted, runControl, same, seedExt, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨objVal, hObj, nonScalar, hDel, nextState⟩ := source_del_step ctrl step
  obtain ⟨restCode, compiledTail, rfl⟩ := compileCode_del_inv lowered
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program emitted
  change savedFrames = frames at saved
  change pc = _ at runControl
  subst savedFrames pc
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  cases cObj with
  | word32 a =>
      have objRel : SpecObjectRel m a objVal := relObj.toObjectRel nonScalar
      obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
      have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
          ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
        intro idx found'
        cases Option.some.inj (found'.symm.trans found1)
        simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
      obtain ⟨mem, invoke, cursor, postHeap⟩ := deleteStep_of_objectRel heap objRel hDel
      have done := exec_unary_void_call (op := .delete) (hf := deleteFn)
        (isAtomic := isAtomic) (trace := fun s => view s.host.runtime.trace) (terminal := terminal)
        (classify := classifyHeapTrap (viewEvents view) fallback)
        (rest := last ++ outer) (frames := frames)
        adapted resolved emitFirst rfl rfl rfl load1 invoke getAtomic
      rw [List.append_assoc]
      have postCharge : WithinCharge mem next.rt.heap := by
        unfold WithinCharge at charge ⊢
        rw [cursor, heapBytes_del hDel]
        exact charge
      have postImage : CodeImage mod tables seed ctx source fn labels stack outer frames view event
          next ⟨replaceHeap initial mem, .running ls (last ++ outer), frames⟩ := by
        refine ⟨?_, ?_, rfl, sc, tail, restCode, last, ls, m, ?_, compiledTail, emitLast,
          rfl, same, seedExt, postHeap, postCharge, ⟨image⟩⟩
        · rw [nextState]; exact trace
        · rw [nextState]; exact world
        · rw [nextState]
      refine ⟨advanceOfTime law (by decide : 0 < 2) done postImage time, rfl, ?_, ?_, ?_⟩
      · simp only [advanceOfTime, atOffset, Nat.add_sub_cancel_left, done]
        rfl
      · rw [nextState]
      · rw [nextState]
  | word64 _ =>
      cases relObj with
      | uint64 => exact False.elim (nonScalar _ rfl)
  | float32 _ =>
      cases relObj with
      | float32 => exact False.elim (nonScalar _ rfl)
  | float64 _ =>
      cases relObj with
      | float => exact False.elim (nonScalar _ rfl)

end FirTalos.HostedSteps
