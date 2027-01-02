module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.ClosureRetainCode
public import FirTalos.Binary.HostedClosureMatches
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.HostedClosureMatches

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperStays (Rewriter)
open Fir.Wasm.Emit.ResidentRuntime (clearClosureApplication)
open Fir.Wasm.Emit.ResidentRuntime (retainClosureCaptures)
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk)
open Fir.Wasm.Emit.ResidentRuntime (offset)
open private rewriter_noncall_fixed instructions_append_eq
  from FirTalos.Binary.HostedClosureMatches

/-- The state after the shared branch's threshold check: a counted closure
loses one reference, while a sticky closure leaves its count unchanged. -/
def closureSharedCountStore (b : Store Unit) (bits count : UInt32) : Store Unit :=
  if stickyRefCountThresholdU32 < count then b
  else { b with mem := b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) (count - 1) }

def closureSharedCountSource : List Fir.Wasm.Instruction :=
  [.i32Const .uint32 stickyRefCountThresholdU32,
    .localGet closureRefCountLocal,
    .i32LtU,
    .ifElse []
      [.localGet objectParam,
        .i32Const .uint32 0,
        .i32Add,
        .localGet closureRefCountLocal,
        .i32Const .uint32 1,
        .i32Sub,
        .i32Store .uint32 (offset headerRefCountOffset)]]

def closureSharedClearSource
    (objectGlobal remainingGlobal : Nat) (projectionCount : UInt32) :
    List Fir.Wasm.Instruction :=
  if projectionCount == 0 then
    clearClosureApplication (ClosureApplicationGlobals.mk objectGlobal remainingGlobal)
  else []

def closureSharedTailSource
    (objectGlobal remainingGlobal : Nat) (descriptor : Array AbiKind)
    (projectionCount : UInt32) : List Fir.Wasm.Instruction :=
  retainClosureCaptures descriptor ++
    closureSharedClearSource objectGlobal remainingGlobal projectionCount

/-- The exact shared closure branch emitted by `beginClosureApplication`:
threshold check and optional parent decrement, capture retains in descriptor
order, then clear the application globals when no projected captures remain. -/
def closureSharedBodySource
    (objectGlobal remainingGlobal : Nat) (descriptor : Array AbiKind)
    (projectionCount : UInt32) : List Fir.Wasm.Instruction :=
  closureSharedCountSource ++
    closureSharedTailSource objectGlobal remainingGlobal descriptor projectionCount

private def closureSharedCountProgram : Wasm.Program :=
  [.const stickyRefCountThresholdU32, .localGet 1, .ltU,
    .iff 0 0 []
      [.localGet 0, .const 0, .add,
        .localGet 1, .const 1, .sub,
        .store32 (UInt32.ofNat headerRefCountOffset)]]

private def closureSharedClearProgram (objectGlobal remainingGlobal : Nat) : Wasm.Program :=
  [.const 0, .globalSet objectGlobal, .const 0, .globalSet remainingGlobal]

private theorem closureSharedCount_adapted
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (rewrite : Rewriter φ)
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {lbls : FirTalos.LabelContext}
    (hObj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0)
    (hCount : FirTalos.findFVar? (f.params.toList ++ f.locals.toList)
      closureRefCountLocal = some 1) :
    FirTalos.instructions sm f lbls (closureSharedCountSource.map φ) =
      .ok closureSharedCountProgram := by
  simp [closureSharedCountSource, closureSharedCountProgram, offset,
    rewrite.ifElse, rewriter_noncall_fixed rewrite,
    FirTalos.Binary.HelperStays.CallsOne, FirTalos.instructions,
    FirTalos.instruction, hObj, hCount, Bind.bind, Except.bind, pure, Except.pure]

private theorem closureSharedClear_adapted
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (rewrite : Rewriter φ)
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {lbls : FirTalos.LabelContext}
    (objectGlobal remainingGlobal : Nat) :
    FirTalos.instructions sm f lbls
      ((clearClosureApplication (ClosureApplicationGlobals.mk objectGlobal remainingGlobal)).map φ) =
      .ok (closureSharedClearProgram objectGlobal remainingGlobal) := by
  simp [clearClosureApplication, closureSharedClearProgram,
    rewriter_noncall_fixed rewrite, FirTalos.Binary.HelperStays.CallsOne,
    FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]

private theorem wp_closureSharedClear_then
    {n : Wasm.Module} {b : Store Unit} {out : Wasm.Mem}
    {bits count projectionCount : UInt32} {objectGlobal remainingGlobal : Nat}
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    (objectAt : b.globals.globals[objectGlobal]? = some (.i32 bits))
    (remainingAt : b.globals.globals[remainingGlobal]? = some (.i32 projectionCount))
    (distinct : objectGlobal ≠ remainingGlobal)
    (done : Wasm.wp n rest Q
      { b with globals := { globals := ((b.globals.globals.set objectGlobal (.i32 0)).set remainingGlobal (.i32 0)) }, mem := out }
      ⟨[.i32 bits], [.i32 count], []⟩ {}) :
    Wasm.wp n (closureSharedClearProgram objectGlobal remainingGlobal ++ rest) Q
      { b with mem := out } ⟨[.i32 bits], [.i32 count], []⟩ {} := by
  have objectAt' : ({ b with mem := out }).globals.globals[objectGlobal]? = some (.i32 bits) := objectAt
  have remainingAt' : ({ b with mem := out }).globals.globals[remainingGlobal]? =
      some (.i32 projectionCount) := remainingAt
  have remainingAfterObject :
      (b.globals.globals.set objectGlobal (.i32 0))[remainingGlobal]? =
        some (.i32 projectionCount) := by
    rw [List.getElem?_set_ne distinct]
    exact remainingAt
  simp only [closureSharedClearProgram, List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_globalSet_cons, objectAt',
    Wasm.wp_const_cons, Wasm.wp_globalSet_cons, remainingAfterObject]
  simpa only [List.take_zero, List.drop_zero, List.nil_append] using done

private theorem wp_closureSharedCount_then
    {n : Wasm.Module} {b bAfter : Store Unit}
    {bits count : UInt32} {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    (inside : bits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (after : bAfter = closureSharedCountStore b bits count)
    (done : Wasm.wp n rest Q bAfter
      ⟨[.i32 bits], [.i32 count], []⟩ {}) :
    Wasm.wp n (closureSharedCountProgram ++ rest) Q b
      ⟨[.i32 bits], [.i32 count], []⟩ {} := by
  subst bAfter
  have objectGet : (⟨[.i32 bits], [.i32 count], []⟩ : Wasm.Locals).get 0 = some (.i32 bits) := rfl
  have countGetAfterAddress :
      (⟨[.i32 bits], [.i32 count], [.i32 bits]⟩ : Wasm.Locals).get 1 = some (.i32 count) := rfl
  have writeInside : bits.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 ≤
      b.mem.pages * wasmPageBytes := by
    have bound := inside
    have offsetValue : (UInt32.ofNat headerRefCountOffset).toNat = 8 := by decide
    rw [offsetValue]
    rw [show headerBytes = 32 by rfl] at bound
    unfold wasmPageBytes at bound ⊢
    omega
  simp only [closureSharedCountProgram, List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases sticky : stickyRefCountThresholdU32 < count
  · have cond : (if stickyRefCountThresholdU32 < count then (1 : UInt32) else 0) ≠ 0 := by
      simp [sticky]
    rw [ite_eq_left cond, Wasm.wp_nil]
    simpa [closureSharedCountStore, sticky] using done
  · have cond : ¬ (if stickyRefCountThresholdU32 < count then (1 : UInt32) else 0) ≠ 0 := by
      simp [sticky]
    rw [ite_eq_right cond]
    simp only [Wasm.wp_localGet_cons, objectGet, Wasm.wp_const_cons,
      Wasm.wp_add_cons, UInt32.zero_add, Wasm.wp_localGet_cons,
      countGetAfterAddress, Wasm.wp_const_cons, Wasm.wp_sub_cons]
    have notTooFar :
        ¬ (bits.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
          b.mem.pages * 65536) := by
      exact Nat.not_lt.mpr (by simpa [wasmPageBytes] using writeInside)
    simp only [Wasm.wp_store32_cons, ite_eq_right notTooFar]
    simpa [closureSharedCountStore, sticky] using done

/-- Proves the adapted nonpersistent shared branch of `beginClosureApplication`.
The retain plan begins after the conditional refcount decrement. -/
theorem wp_closureSharedBody
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (rewrite : Rewriter φ)
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {lbls : FirTalos.LabelContext}
    (hObj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0)
    (hCount : FirTalos.findFVar? (f.params.toList ++ f.locals.toList)
      closureRefCountLocal = some 1)
    {objectGlobal remainingGlobal : Nat} {descriptor : Array AbiKind}
    {projectionCount : UInt32} {prog : Wasm.Program}
    (projectionCountEq : projectionCount = UInt32.ofNat (projectedCaptureCount descriptor))
    (adapted : FirTalos.instructions sm f lbls
      ((closureSharedBodySource objectGlobal remainingGlobal descriptor projectionCount).map φ) = .ok prog)
    {n : Wasm.Module} {b bAfter : Store Unit}
    {bits count : UInt32} {out : Wasm.Mem}
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    (inside : bits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (objectAt : b.globals.globals[objectGlobal]? = some (.i32 bits))
    (remainingAt : b.globals.globals[remainingGlobal]? = some (.i32 projectionCount))
    (globalsDistinct : objectGlobal ≠ remainingGlobal)
    (countStore : bAfter = closureSharedCountStore b bits count)
    (plan : ClosureRetainPlan sm n φ bits out descriptor.toList 0 bAfter)
    (hCont : ∀ (pc : UInt32),
      pc = UInt32.ofNat (projectedCaptureCount descriptor) →
      let b' : Store Unit :=
        if pc == 0 then
          { bAfter with globals := { globals :=
              ((bAfter.globals.globals.set objectGlobal (.i32 0)).set
                remainingGlobal (.i32 0)) }, mem := out }
        else { bAfter with mem := out }
      Wasm.wp n rest Q b' ⟨[.i32 bits], [.i32 count], []⟩ {}) :
    Wasm.wp n (prog ++ rest) Q b ⟨[.i32 bits], [.i32 count], []⟩ {} := by
  simp only [closureSharedBodySource, List.map_append] at adapted
  obtain ⟨countProg, tailProg, hCountProg, hTailProg, hJoin⟩ :=
    instructions_append_eq (xs := closureSharedCountSource.map φ)
      (ys := (closureSharedTailSource objectGlobal remainingGlobal descriptor projectionCount).map φ) adapted
  have hCountPhysical : countProg = closureSharedCountProgram := by
    have hCountAdapt := closureSharedCount_adapted (sm := sm) (f := f) (lbls := lbls)
      rewrite hObj hCount
    exact (Except.ok.inj (hCountProg.symm.trans hCountAdapt))
  simp only [closureSharedTailSource, List.map_append] at hTailProg
  obtain ⟨retainProg, clearProg, hRetainAdapt, hClearAdapt, hTailJoin⟩ :=
    instructions_append_eq (xs := (retainClosureCaptures descriptor).map φ)
      (ys := (closureSharedClearSource objectGlobal remainingGlobal projectionCount).map φ) hTailProg
  have hClearPhysical : clearProg =
      (if projectionCount == 0 then
        closureSharedClearProgram objectGlobal remainingGlobal else []) := by
    by_cases zero : projectionCount == 0
    · simp only [closureSharedClearSource, zero, ↓reduceIte] at hClearAdapt
      have hClear := closureSharedClear_adapted (sm := sm) (f := f) (lbls := lbls)
        rewrite objectGlobal remainingGlobal
      simpa [zero] using (Except.ok.inj (hClearAdapt.symm.trans hClear))
    · simp only [closureSharedClearSource, zero, Bool.false_eq_true, ↓reduceIte] at hClearAdapt
      simp only [List.map_nil, FirTalos.instructions, pure, Except.pure] at hClearAdapt
      simpa [zero] using (Except.ok.inj hClearAdapt).symm
  have bAfterObj : bAfter.globals.globals[objectGlobal]? = some (.i32 bits) := by
    rw [countStore]
    by_cases sticky : stickyRefCountThresholdU32 < count
    · simp [closureSharedCountStore, sticky, objectAt]
    · simp [closureSharedCountStore, sticky, objectAt]
  have bAfterRem : bAfter.globals.globals[remainingGlobal]? =
      some (.i32 projectionCount) := by
    rw [countStore]
    by_cases sticky : stickyRefCountThresholdU32 < count
    · simp [closureSharedCountStore, sticky, remainingAt]
    · simp [closureSharedCountStore, sticky, remainingAt]
  have hClearDone : Wasm.wp n (clearProg ++ rest) Q { bAfter with mem := out }
      ⟨[.i32 bits], [.i32 count], []⟩ {} := by
    by_cases zero : projectionCount == 0
    · have hClearProg : clearProg = closureSharedClearProgram objectGlobal remainingGlobal := by
        simpa [zero] using hClearPhysical
      rw [hClearProg]
      exact wp_closureSharedClear_then bAfterObj bAfterRem globalsDistinct
        (by simpa [zero] using hCont projectionCount (by simpa using projectionCountEq))
    · have hClearProg : clearProg = [] := by simpa [zero] using hClearPhysical
      rw [hClearProg]
      simp only [List.nil_append]
      simpa [zero] using hCont projectionCount (by simpa using projectionCountEq)
  have hRetainDone := wp_retainClosureCaptures_shared rewrite hObj hRetainAdapt
    plan hClearDone
  have hTailDone : Wasm.wp n (tailProg ++ rest) Q bAfter
      ⟨[.i32 bits], [.i32 count], []⟩ {} := by
    simpa only [hTailJoin, List.append_assoc] using hRetainDone
  rw [hJoin, hCountPhysical]
  simpa only [List.append_assoc] using
    (wp_closureSharedCount_then inside countStore hTailDone)

end FirTalos.Linking
