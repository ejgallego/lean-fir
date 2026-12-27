import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.HostedClosureMatches
import FirTalos.Binary.ClosureRetainPlan

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperStays (Rewriter)
open private retainClosureCapture retainClosureCaptures equalsConst offset
  from Fir.Wasm.Emit.ResidentRuntime
open private rewriter_noncall_fixed from FirTalos.Binary.HostedClosureMatches
open private instructions_append_eq from FirTalos.Binary.HostedClosureMatches

private def retainCaptureProgram (idx : Nat) (off : UInt32) : Wasm.Program :=
  [.localGet 0, .load32 off, .const 0, .eq,
    .iff 0 0 [] [.localGet 0, .load32 off, .call idx]]

private def retainProgram (idx : Nat) : List AbiKind → Nat → Wasm.Program
  | [], _ => []
  | kind :: kinds, j =>
      (if kind.isObjectField then
        retainCaptureProgram idx
          (UInt32.ofNat (Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.captureSlotBytes * j))
       else []) ++ retainProgram idx kinds (j + 1)

private def retainSource (kinds : List AbiKind) (j : Nat) : List Fir.Wasm.Instruction :=
  match kinds with
  | [] => []
  | kind :: tail =>
      (if kind.isObjectField then retainClosureCapture j else []) ++ retainSource tail (j + 1)

private theorem retainSource_zipIdx (kinds : List AbiKind) (j : Nat) :
    (kinds.zipIdx j).flatMap (fun (kind, index) =>
      if kind.isObjectField then retainClosureCapture index else []) = retainSource kinds j := by
  induction kinds generalizing j with
  | nil => rfl
  | cons kind kinds ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, retainSource]
      by_cases h : kind.isObjectField = true <;> simp [h, ih]

private theorem retainClosureCaptures_eq (descriptor : Array AbiKind) :
    retainClosureCaptures descriptor = retainSource descriptor.toList 0 := by
  simp only [retainClosureCaptures, retainSource_zipIdx]

private theorem retainCapture_adapted
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (rewrite : Rewriter φ)
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {lbls : FirTalos.LabelContext}
    {j idx : Nat} {name : Lean.Name} {pre : Wasm.Program}
    (hObj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0)
    (hCall : φ (.call (.runtime (.inc 1 true))) = .call (.declaration name))
    (hIndex : FirTalos.callIndex? sm (.declaration name) = some idx)
    (adapted : FirTalos.instructions sm f lbls ((retainClosureCapture j).map φ) = .ok pre) :
    pre = retainCaptureProgram idx
      (UInt32.ofNat (Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.captureSlotBytes * j)) := by
  have h : @Except.ok FirTalos.AdapterError Wasm.Program
        (retainCaptureProgram idx
          (UInt32.ofNat (Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.captureSlotBytes * j))) =
      @Except.ok FirTalos.AdapterError Wasm.Program pre := by
    simpa only [retainClosureCapture, equalsConst, offset, rewrite.ifElse,
      rewriter_noncall_fixed rewrite, FirTalos.instructions, FirTalos.instruction,
      retainCaptureProgram, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, FirTalos.Binary.HelperStays.CallsOne,
      hObj, hCall, hIndex, Bind.bind, Except.bind, pure, Except.pure] using adapted
  exact (Except.ok.inj h).symm

private theorem wp_retainCapture_then
    {n : Wasm.Module} {b : Store Unit} {bits count : UInt32}
    {idx : Nat} {off : UInt32} {mem : Wasm.Mem}
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    (inside : bits.toNat + off.toNat + 4 ≤ b.mem.pages * 65536)
    (unchanged : b.mem.read32 (bits + off) = 0 → mem = b.mem)
    (run : b.mem.read32 (bits + off) ≠ 0 →
      TerminatesWith {} n idx b [.i32 (b.mem.read32 (bits + off))]
        (fun st vs => st = { b with mem := mem } ∧ vs = []))
    (done : Wasm.wp n rest Q { b with mem := mem }
      ⟨[.i32 bits], [.i32 count], []⟩ {}) :
    Wasm.wp n (retainCaptureProgram idx off ++ rest) Q b
      ⟨[.i32 bits], [.i32 count], []⟩ {} := by
  have get : (⟨[.i32 bits], [.i32 count], []⟩ : Wasm.Locals).get 0 = some (.i32 bits) := rfl
  have bound : ¬ (bits.toNat + off.toNat + 4 > b.mem.pages * 65536) := by omega
  simp only [retainCaptureProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, get, Wasm.wp_load32_cons, bound, ite_false,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hz : b.mem.read32 (bits + off) = 0
  · have branch :
        (if (if b.mem.read32 (bits + off) = 0 then (1 : UInt32) else 0) ≠ 0 then
          ([] : Wasm.Program)
        else [.localGet 0, .load32 off, .call idx]) = [] := by
      simp [hz]
    rw [branch, Wasm.wp_nil]
    simpa [unchanged hz] using done
  · have branch :
        (if (if b.mem.read32 (bits + off) = 0 then (1 : UInt32) else 0) ≠ 0 then
          ([] : Wasm.Program)
        else [.localGet 0, .load32 off, .call idx]) =
          [.localGet 0, .load32 off, .call idx] := by
      simp [hz]
    rw [branch]
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_load32_cons, bound, ite_false]
    apply Wasm.wp_call_tw (run hz)
    intro st vs finish
    rcases finish with ⟨rfl, rfl⟩
    simpa only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append] using done

private theorem wp_retainSource
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (rewrite : Rewriter φ)
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {lbls : FirTalos.LabelContext}
    (hObj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0)
    {kinds : List AbiKind} {j : Nat} {prog : Wasm.Program}
    {n : Wasm.Module} {bits count : UInt32} {out : Wasm.Mem}
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program} {b : Store Unit}
    (adapted : FirTalos.instructions sm f lbls ((retainSource kinds j).map φ) = .ok prog)
    (plan : ClosureRetainPlan sm n φ bits out kinds j b)
    (done : Wasm.wp n rest Q { b with mem := out }
      ⟨[.i32 bits], [.i32 count], []⟩ {}) :
    Wasm.wp n (prog ++ rest) Q b ⟨[.i32 bits], [.i32 count], []⟩ {} := by
  induction kinds generalizing j prog b with
  | nil =>
      simp only [retainSource] at adapted
      simp only [List.map_nil] at adapted
      have hNil : FirTalos.instructions sm f lbls ([] : List Fir.Wasm.Instruction) = .ok [] := by
        simp only [FirTalos.instructions, pure, Except.pure]
      rw [hNil] at adapted
      have hProg : prog = [] := (Except.ok.inj adapted).symm
      have hOut : out = b.mem := plan
      subst prog
      simpa [hOut] using done
  | cons kind kinds ih =>
      simp only [retainSource, List.map_append] at adapted
      by_cases hKind : kind.isObjectField = true
      · simp only [hKind, ↓reduceIte] at adapted
        simp only [ClosureRetainPlan, hKind, ↓reduceIte] at plan
        obtain ⟨inside, name, idx, mem, hCall, hIndex, unchanged, run, nextPlan⟩ := plan
        obtain ⟨pre, tail, hPre, hTail, hJoin⟩ :=
          instructions_append_eq (xs := (retainClosureCapture j).map φ)
            (ys := (retainSource kinds (j + 1)).map φ) adapted
        have hCapture := retainCapture_adapted rewrite hObj hCall hIndex hPre
        have hTail : Wasm.wp n (tail ++ rest) Q { b with mem := mem }
            ⟨[.i32 bits], [.i32 count], []⟩ {} :=
          ih (j := j + 1) (prog := tail) (b := { b with mem := mem }) hTail nextPlan done
        rw [hJoin, hCapture]
        exact wp_retainCapture_then inside unchanged run hTail
      · have hFalse : kind.isObjectField = false := Bool.eq_false_iff.mpr hKind
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte] at adapted
        simp only [ClosureRetainPlan, hFalse, Bool.false_eq_true, ↓reduceIte] at plan
        obtain ⟨pre, tail, hPre, hTail, hJoin⟩ :=
          instructions_append_eq (xs := []) (ys := (retainSource kinds (j + 1)).map φ) adapted
        have hEmpty : pre = [] := by
          simp only [FirTalos.instructions, pure, Except.pure] at hPre
          exact (Except.ok.inj hPre).symm
        have hTail : Wasm.wp n (tail ++ rest) Q b
            ⟨[.i32 bits], [.i32 count], []⟩ {} :=
          ih (j := j + 1) (prog := tail) (b := b) hTail plan done
        rw [hJoin, hEmpty]
        simpa using hTail

/-- The linked retain sequence preserves the object argument and count local,
and follows the per-capture linked call and memory post-state supplied by the
retain plan. -/
theorem wp_retainClosureCaptures_shared
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (rewrite : Rewriter φ)
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {lbls : FirTalos.LabelContext}
    (hObj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0)
    {descriptor : Array AbiKind} {prog : Wasm.Program}
    (adapted : FirTalos.instructions sm f lbls ((retainClosureCaptures descriptor).map φ) = .ok prog)
    {n : Wasm.Module} {b : Store Unit} {bits count : UInt32} {out : Wasm.Mem}
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    (plan : ClosureRetainPlan sm n φ bits out descriptor.toList 0 b)
    (done : Wasm.wp n rest Q { b with mem := out }
      ⟨[.i32 bits], [.i32 count], []⟩ {}) :
    Wasm.wp n (prog ++ rest) Q b ⟨[.i32 bits], [.i32 count], []⟩ {} := by
  rw [retainClosureCaptures_eq] at adapted
  exact wp_retainSource rewrite hObj adapted plan done
