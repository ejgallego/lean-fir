import FirTalos.Binary.JointNatBitwise
import FirTalos.Binary.JointNatDivHost
import FirTalos.Binary.NatDivInputs

/-! # Typed division calls retain separation of the two operands -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatDiv

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.NatDivInputs
open FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open private array_to_two allLent_of_all_borrow from FirTalos.Binary.NatDecisionContract
open private nat_value_dec_of_admits from FirTalos.Binary.JointNatBitwise

/-- Only the wide path borrows writable storage from the dividend. The
separation conclusion concerns that path alone. Aliased calls are admitted. -/
def WideFrame (t : MemoryState) (a b : Word32) (x y : Nat) : Prop :=
  2^64 ≤ y → 32 ≤ x.log2 - y.log2 →
  a ≠ b ∧ ∀ i < (naturalLimbs x).length, let p := a.value + 32 + 8 * i
    p + 8 ≤ t.heapCursor ∧
    (p + 8 ≤ b.value ∨ b.value + (32 + 8 * (naturalLimbs y).length) ≤ p)

/-- Strengthen the two-operand host calculation from JointNatBitwise
while the source locations and the heap relation are still available. -/
theorem typed_inputs {mod : Spec.Module} {entry : Name}
    {tables : ClosureTables} {s t : MemoryState} {start : Nat} {nm : Name} {wL wR : Word32}
    {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable nm = some (fn2 opFn))
    (hNotRead : isArrayRead nm = false)
    (hArgTypes : Spec.argTypes .bits32 nm = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor nm = .owned)
    (hTwo : TwoObjects mod nm)
    (hView : Mirrors start s t)
    (hBase : heapBase ≤ start)
    (hCall : TypedCall mod tables nm #[.word32 wL, .word32 wR] s) :
    ∃ x y : Nat,
      NaturalRep t wL x ∧ NaturalRep t wR y ∧
      LiveNaturalBlock s wL x ∧ LiveNaturalBlock s wR y ∧
      WideFrame t wL wR x y ∧
      ∀ w : Nat,
        tableHostIn mod nm #[.word32 wL, .word32 wR] s w =
          if hFits : opFn x y ≤ maxImmediatePayload then
            .ok (.word32 (Word32.encodeImmediate (opFn x y) hFits)) s w none
          else
            Primitives.place "allocate a primitive result" (cellBytes (Spec.HeapObject.natural (opFn x y)))
              (allocateNatural · (opFn x y)) s w := by
  obtain ⟨q, h, am, rfl, wf, typed, live, _, mem, vals⟩ := hCall
  obtain ⟨_, d, found, ext, params, _, pub, mode, _, bound⟩ := wf
  obtain ⟨d', _, found', ext', quiet, _, hBorrow, hRet⟩ := hTwo
  cases found.symm.trans found'
  have hIO : q.publicIO = false := pub.symm.trans (prog.priv _ d found _ ext' quiet)
  have hSz : q.args.size = 2 := by simpa using vals.1.symm
  obtain ⟨v0, v1, hArgs⟩ := array_to_two hSz
  simp only [Spec.Request.typed, hIO, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true] at typed
  have hBoth : Spec.ArgType.nat.admits h v0 = true ∧ Spec.ArgType.nat.admits h v1 = true := by
    simpa using typed.1.1
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hLive1 : LiveValue h v1 := fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c0, x, hC0, hR0⟩ := reads_nat hBoth.1 hLive0
  obtain ⟨c1, y, hC1, hR1⟩ := reads_nat hBoth.2 hLive1
  have hVal0 : SpecValueRel am (.word32 wL) v0 := by
    have := vals.2 0 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hVal1 : SpecValueRel am (.word32 wR) v1 := by
    have := vals.2 1 (by simp) (by simp [hArgs]); simpa [hArgs] using this
  have hDec0 := nat_value_dec_of_admits hC0 hR0
  have hDec1 := nat_value_dec_of_admits hC1 hR1
  have hCanon : CanonicalNaturalHeap h s am :=
    StringPosRaw.canonicalNaturalHeap_of_memRel hView hBase mem
  obtain ⟨hRepL, hBlkL⟩ :=
    liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal0 hLive0 hDec0
  obtain ⟨hRepR, hBlkR⟩ :=
    liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal1 hLive1 hDec1
  refine ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, ?_, fun w => ?_⟩
  · intro large gap
    have order := wide_order gap
    rcases hDec0 with ⟨hb, _⟩ | ⟨l, c, rfl, atL, numL⟩
    · change x ≤ 2147483647 at hb
      omega
    rcases hDec1 with ⟨hb, _⟩ | ⟨r, d, rfl, atR, numR⟩
    · change y ≤ 2147483647 at hb
      omega
    cases hRepL with
    | immediate fits => unfold maxImmediatePayload at fits; omega
    | heap a left =>
      cases hRepR with
      | immediate fits => unfold maxImmediatePayload at fits; omega
      | heap b right =>
        have rel := hView.heapRel mem.heap mem.2.blocks
        have frame := dividend_frame rel hVal0 hVal1 hLive0 hLive1 atL atR numL numR
          left.headerRead right.headerRead order
        rw [left.limbCount, right.allocationBytes] at frame
        exact frame
  have hOwned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start prog.accepted).1).mode found).trans hOwnedFor)
  have hLent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow hBorrow
  have hContents : contents h q.args = some [c0, c1] := by simp [contents, hArgs, hC0, hC1]
  have hRun : fn2 opFn [c0, c1] = some (Leaf.give (opFn x y)) := by simp [fn2, fn2?, hR0, hR1]
  have hHostEq : tableHostIn mod q.name #[.word32 wL, .word32 wR] s w = answerIn s w (Leaf.give (opFn x y)) := by
    simp only [tableHostIn, hNotRead, Bool.false_eq_true, ↓reduceIte]
    unfold leafHostIn
    obtain ⟨hSameC, hLentAt⟩ := arguments_eq mem.heap (fun _ m => LiveArgs.value live m) bound vals
    simp only [found, ← params, hLentAt, hLent, mode, hOwned,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      Bool.and_self, ↓reduceIte, hSameC, hContents, Option.bind_some]
    have hSc : scalarTable q.name [c0, c1] = some (Leaf.give (opFn x y)) := by
      change (do (← leafTable q.name) [c0, c1]) = _
      simp [hRow, hRun]
    rw [hSc]
    have hHasTy : hasType (Leaf.give (opFn x y)) .tobject = true := by
      unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
    simp [hRet, hHasTy, Leaf.allowed]
  rw [hHostEq]
  unfold Leaf.give instLeafNat; dsimp only
  by_cases hFits : opFn x y ≤ maxImmediatePayload
  · simp [hFits, answerIn, answer]
  · simp [hFits, answerIn, allocateLeaf]

end FirTalos.Linking.Joint.NatDiv
