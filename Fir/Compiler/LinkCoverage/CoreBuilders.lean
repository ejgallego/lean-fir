import Fir.Compiler.LinkCoverage.Batch1

/-!
# Metadata checks made by the resident builders
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

/-- Exactly the byte-count check performed before allocating a resident string. -/
def StringFits (s : String) : Prop :=
  s.toUTF8.data.toList.length ≤ Concrete.maxImmediatePayload

/-- An immediate needs no heap block. A large natural must fit with its header. -/
def NaturalFits (n : Nat) : Prop :=
  n ≤ Concrete.maxImmediatePayload ∨
    (Concrete.naturalLimbs n).length < (UInt32.size - Concrete.headerBytes) / Concrete.naturalLimbBytes

/-- The allocation includes the capture slots, the common header and padding. -/
def CapturesFit (count : Nat) : Prop :=
  Concrete.align8 (Concrete.headerBytes + Concrete.captureSlotBytes * count) < UInt32.size

private theorem immediateWord (n : Nat) (small : n ≤ Concrete.maxImmediatePayload) :
    n * 2 + 1 < UInt32.size := by
  change n ≤ 2147483647 at small
  change n * 2 + 1 < 4294967296
  omega

theorem string (s : String) (k : AbiKind) (fit : StringFits s)
    (abi : (RuntimeOp.literal (.str s) k).abiWellFormed = true) :
    CoreLinkableRuntimeOp (.literal (.str s) k) := by
  have good : (k == .object || k == .tobject) = true := abi
  have alloc : Concrete.align8 (Concrete.headerBytes + s.toUTF8.data.toList.length) < UInt32.size := by
    change s.toUTF8.data.toList.length ≤ 2147483647 at fit
    change ((32 + s.toUTF8.data.toList.length + 7) / 8) * 8 < 4294967296
    omega
  refine ⟨good, ?_⟩
  unfold ResidentLiteral.literalFunction rlitStringFn rlitCheckedByteCount rlitCheckedWord
  unfold StringFits at fit
  simp only [abi, good, fit, alloc, ↓reduceIte]
  rfl

theorem naturalSelected (n : Nat) (k : AbiKind)
    (repr : k = .tobject ∨ (k = .tagged ∧ n ≤ Concrete.maxImmediatePayload)) :
    ResidentLiteral.isNaturalLiteral (.literal (.nat n) k) = true := by
    rcases repr with h | ⟨h,s⟩
    · subst k
      simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural,
        ResidentLiteral.isBigNatural]
      omega
    · subst k
      simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, s]

theorem natural (n : Nat) (k : AbiKind) (fit : NaturalFits n)
    (repr : k = .tobject ∨ (k = .tagged ∧ n ≤ Concrete.maxImmediatePayload)) :
    CoreLinkableRuntimeOp (.literal (.nat n) k) := by
  have abi : (RuntimeOp.literal (.nat n) k).abiWellFormed = true := by
    rcases repr with h | ⟨h,_⟩ <;> subst k <;> rfl
  have good := naturalSelected n k repr
  refine ⟨good, ?_⟩
  unfold ResidentLiteral.literalFunction rlitNaturalFn rlitCheckedWord
  simp only [abi, good, ↓reduceIte]
  by_cases small : n ≤ Concrete.maxImmediatePayload
  · simp only [small, immediateWord n small, ↓reduceIte]
    rfl
  · have count := fit.resolve_left small
    change (Concrete.naturalLimbs n).length < 536870908 at count
    have word : (Concrete.naturalLimbs n).length < UInt32.size := by
      change _ < 4294967296
      omega
    have alloc : Concrete.align8 (Concrete.headerBytes +
        Concrete.naturalLimbBytes * (Concrete.naturalLimbs n).length) < UInt32.size := by
      change ((32 + 8 * (Concrete.naturalLimbs n).length + 7) / 8) * 8 < 4294967296
      omega
    simp only [small, word, alloc, ↓reduceIte]
    rfl

theorem constructor (info : LCNF.CtorInfo) (fields : Array AbiKind) (k : AbiKind)
    (layout : Spec.layoutFits .bits32 .leanC info = true)
    (abi : (RuntimeOp.allocCtor info fields k).abiWellFormed = true) :
    CoreLinkableRuntimeOp (.allocCtor info fields k) := by
  change (ResidentConstructor.constructorFunction 0 (.allocCtor info fields k)).isOk = true
  unfold ResidentConstructor.constructorFunction rctorCheckedWord
  simp only [abi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  by_cases empty : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0
  · have tag : info.cidx ≤ Concrete.maxImmediatePayload := by
      simp [Spec.layoutFits, LCNF.CtorInfo.isRef, empty.1, empty.2.1, empty.2.2] at layout
      exact of_decide_eq_true layout
    simp only [empty, tag, immediateWord info.cidx tag, ↓reduceIte]
    rfl
  · have ref : info.isRef = true := by
      simp [LCNF.CtorInfo.isRef]
      omega
    simp only [Spec.layoutFits, ref, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at layout
    change (info.cidx ≤ 243 ∧ info.size ≤ 255) ∧ info.usize * 4 + info.ssize ≤ 1023 at layout
    have tag : info.cidx < UInt32.size := by change _ < 4294967296; omega
    have obj : info.size < UInt32.size := by change _ < 4294967296; omega
    have usize : info.usize < UInt32.size := by change _ < 4294967296; omega
    have scalar : info.ssize < UInt32.size := by change _ < 4294967296; omega
    have alloc : (Concrete.ConstructorLayout.ofInfo info).allocationBytes < UInt32.size := by
      change ((32 + 4 * (info.size + info.usize) + info.ssize + 7) / 8) * 8 < 4294967296
      omega
    simp only [empty, tag, obj, usize, scalar, alloc, ↓reduceIte]
    rfl

theorem objectProjection {index : Nat} {k : AbiKind}
    (offset : objectFieldOffsetFitsU32 index = true) (field : k.isObjectField = true) :
    CoreLinkableRuntimeOp (.objectProj index k) := by
  refine ⟨?_, of_decide_eq_true offset⟩
  cases k <;> first | rfl | cases field

theorem scalarProjection {width off : Nat} {k : AbiKind}
    (offset : scalarFieldOffsetFitsU32 width off = true) (field : k.isScalar = true) :
    CoreLinkableRuntimeOp (.scalarProj width off k) := by
  refine ⟨?_, of_decide_eq_true offset⟩
  cases k <;> first | rfl | cases field

private theorem slot {index : Nat} (offset : ConstructorField.slotOffset index < UInt32.size) :
    index < UInt32.size := by
  change 32 + 4 * index < UInt32.size at offset
  omega

theorem objectSet {index : Nat} {k : AbiKind}
    (offset : objectFieldOffsetFitsU32 index = true)
    (abi : (RuntimeOp.objectSet index k).abiWellFormed = true) :
    CoreLinkableRuntimeOp (.objectSet index k) := by
  have fit : ConstructorField.slotOffset index < UInt32.size := of_decide_eq_true offset
  change (ResidentMutation.setterFunction 0 (.objectSet index k)).isOk = true
  unfold ResidentMutation.setterFunction
  simp only [abi, ↓reduceIte, RuntimeOp.constructorAccess]
  unfold rmutObjectSetFn rmutCheckedOffset
  simp only [fit, slot fit, ↓reduceIte]
  rfl

theorem usizeSet {index : Nat} (offset : objectFieldOffsetFitsU32 index = true) :
    CoreLinkableRuntimeOp (.usizeSet index) := by
  have fit : ConstructorField.slotOffset index < UInt32.size := of_decide_eq_true offset
  change (ResidentMutation.setterFunction 0 (.usizeSet index)).isOk = true
  unfold ResidentMutation.setterFunction
  simp only [RuntimeOp.abiWellFormed, ↓reduceIte, RuntimeOp.constructorAccess]
  unfold rmutUsizeSetFn rmutCheckedOffset
  simp only [fit, slot fit, ↓reduceIte]
  rfl

theorem scalarSet {width off : Nat} {k : AbiKind}
    (offset : scalarFieldOffsetFitsU32 width off = true)
    (scalar : supportedScalarProjectionKind k = true) :
    CoreLinkableRuntimeOp (.scalarSet width off k) := by
  have fit : ConstructorField.scalarOffset width off < UInt32.size := of_decide_eq_true offset
  have room : width < UInt32.size ∧ off + 8 < UInt32.size := by
    change 32 + 4 * width + off < UInt32.size at fit
    omega
  have byte1 : off + 1 < UInt32.size := by omega
  have byte2 : off + 2 < UInt32.size := by omega
  have byte4 : off + 4 < UInt32.size := by omega
  have abi : (RuntimeOp.scalarSet width off k).abiWellFormed = true := by
    cases k <;> first | rfl | cases scalar
  change (ResidentMutation.setterFunction 0 (.scalarSet width off k)).isOk = true
  unfold ResidentMutation.setterFunction
  simp only [abi, ↓reduceIte, RuntimeOp.constructorAccess]
  unfold rmutScalarSetFn rmutCheckedOffset
  cases k <;> try cases scalar
  all_goals
    simp only [rmutScalarBytes, fit, room.1, byte1, byte2, byte4, room.2, ↓reduceIte]
    rfl

theorem CapturesFit.mono {a b : Nat} (h : CapturesFit b) (le : a ≤ b) : CapturesFit a := by
  change ((32 + 8 * b + 7) / 8) * 8 < 4294967296 at h
  change ((32 + 8 * a + 7) / 8) * 8 < 4294967296
  omega

theorem CapturesFit.lt {a : Nat} (h : CapturesFit a) : a < UInt32.size := by
  change ((32 + 8 * a + 7) / 8) * 8 < UInt32.size at h
  omega

theorem closureProjection {target : Name} {arity fixed index : Nat} {k : AbiKind}
    (fit : CapturesFit index) (kind : k ≠ .reuseToken) (value : k ≠ .erased) :
    CoreLinkableRuntimeOp (.closureProj target arity fixed index k) := by
  refine ⟨?_, ?_⟩
  · cases k <;> first | contradiction | rfl
  · change ((32 + 8 * index + 7) / 8) * 8 < UInt32.size at fit
    change 32 + 8 * index < UInt32.size
    omega

theorem partialApplication {name : Name} {arity fixed : Nat} {fields : Array AbiKind} {k : AbiKind}
    (bound : arity < UInt32.size) (fit : CapturesFit fields.size) (kind : k.isObjectLike = true) :
    CoreLinkableRuntimeOp (.partialApply name arity fixed fields k) :=
  ⟨kind, bound, fit.lt, fit⟩

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
