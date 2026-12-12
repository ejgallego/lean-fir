import FirBlueprint.Targets.UnifiedScalarFlowCheck

/-! The flow scan subsumes the adjacent UInt64 check. It can also
prove a sharp bound across a sequence of increments, and use the unboxed
result to justify another round trip. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private checkBody_sound from FirBlueprint.Targets.UnifiedKnownBox

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

theorem of_known {code} (ok : KnownBox.checkBody code = true) :
    checkBody .unknown code = true := by
  obtain ⟨spec, rfl⟩ := checkBody_sound ok
  simp [KnownBox.sourceBody, checkBody, checkLet, Static.checkValue, afterLet,
    spec.scalarValue, spec.boxedValue, spec.resultValue, spec.resultType,
    literalFact, boxFact, unboxOK, KnownBox.sameType, BoxedScalarKind.semanticType]

theorem refuses_wrong_kind (x : UInt32) :
    checkBody .unknown (KnownBox.wrongKindBody x) = false := by
  simp [KnownBox.wrongKindBody, KnownBox.scalar32Decl, KnownBox.box32Decl,
    KnownBox.unboxDecl, checkBody, checkLet, afterLet, literalFact, boxFact,
    unboxOK, KnownBox.sameType, BoxedScalarKind.semanticType]

theorem refuses_unverified_input :
    checkBody .unknown KnownBox.parameterUnboxBody = false := by
  simp [KnownBox.parameterUnboxBody, KnownBox.parameterUnboxDecl, checkBody,
    checkLet, unboxOK]

def increments (id : FVarId) : List Nat → LCNF.Code .impure → LCNF.Code .impure
  | [], tail => tail
  | n :: ns, tail => .inc id n true false (increments id ns tail)

theorem increments_iff {limit : Nat} (fits : limit < UInt32.size)
    (id : FVarId) (k : BoxedScalarKind) (ns : List Nat) (tail : LCNF.Code .impure) :
    checkBody (.boxed id k limit) (increments id ns tail) = true ↔
      limit + ns.sum < UInt32.size ∧ checkBody (.boxed id k (limit + ns.sum)) tail = true := by
  induction ns generalizing limit with
  | nil => simp [increments, fits]
  | cons n ns ih =>
    simp only [increments, checkBody, checkInc, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, afterInc, List.sum_cons, ← Nat.add_assoc]
    constructor
    · rintro ⟨small, pass⟩
      exact (ih small).mp pass
    · rintro ⟨all, pass⟩
      have small : limit + n < UInt32.size := by omega
      exact ⟨small, (ih small).mpr ⟨all, pass⟩⟩

/-- The second box gets a new reference counter even if the first
reached the largest representable count. -/
def twice (x : UInt64) (first second : List Nat) : LCNF.Code .impure :=
  .let (KnownBox.scalarDecl x) <|
  .let KnownBox.boxDecl <| increments KnownBox.boxedId first <|
  .let KnownBox.unboxDecl <|
  .let { KnownBox.alphaBoxDecl with value := .box LCNF.ImpureType.uint64 KnownBox.resultId } <|
  increments KnownBox.alphaBoxedId second <|
  .let KnownBox.alphaUnboxDecl <| .return KnownBox.alphaResultId

theorem twice_iff (x : UInt64) (first second : List Nat) :
    check (KnownBox.programFromBody (twice x first second)) = true ↔
      1 + first.sum < UInt32.size ∧ 1 + second.sum < UInt32.size := by
  simp [check, KnownBox.programFromBody, KnownBox.declaration, twice,
    KnownBox.scalarDecl, KnownBox.boxDecl, KnownBox.unboxDecl,
    KnownBox.alphaBoxDecl, KnownBox.alphaUnboxDecl, checkBody, checkLet,
    Static.checkValue, afterLet, literalFact, boxFact, unboxOK,
    KnownBox.sameType, BoxedScalarKind.semanticType, increments_iff (by decide : 1 < UInt32.size)]


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
