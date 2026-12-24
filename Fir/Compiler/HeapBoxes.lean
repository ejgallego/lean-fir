import Fir.Compiler.HeapHeadroom
import Fir.Compiler.HeapLiterals
import Fir.Wasm.ValidateLaws

/-!
# Checked scalar box bindings and the mixed heap

A successful Tier 1 box binding preserves the source payload representation
only when the checker’s `RC.fits` relation accepts its declared result type.
The fit is kept explicit here because the public ownership checker does not
currently expose a site-specific certificate accessor.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {type : Expr} {x : FVarId} {mod : Spec.Module}
  {policy : Spec.ExclusivityPolicy .bits32} {oracle : Spec.ExternalOracle .bits32}
  {st next : Spec.State .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}

/-- The declared result representation is accepted by the same `RC.fits`
guard that the Tier 1 checker uses for a `.box` leaf. -/
def BoxOutputFits (decl : LCNF.LetDecl .impure) (scalarType : ScalarType) : Prop :=
  ∃ resultType, ImpureType.ofExpr? decl.type = some resultType ∧
    Spec.RC.fits (Spec.RC.boxType .bits32 scalarType) resultType

theorem Payload.box_has_type {scalar : Spec.ScalarValue .bits32}
    {heap heap' : Spec.Heap .bits32} {value : Spec.Value .bits32}
    (run : Payload.source heap (.box scalar) = .ok (heap', value)) :
    Spec.RC.HasType value (Spec.RC.boxType .bits32 scalar.type) := by
  by_cases tagged : scalar.type.boxIsTagged .bits32
  · have small := tagged_bits tagged
    have smallConcrete : scalar.bits ≤ maxImmediatePayload := by
      change scalar.bits ≤ WordSize.bits32.maxTaggedPayload
      exact small
    have tagSource : Spec.tag scalar.bits =
        .ok (.object (.tagged scalar.bits small)) := by
      simp [Spec.tag, smallConcrete]
    have source : Payload.source heap (.box scalar) =
        Except.ok (heap, .object (.tagged scalar.bits small)) := by
      unfold Payload.source
      simp only [tagged, ↓reduceIte]
      rw [tagSource]
      rfl
    rw [source] at run
    have pairEq : Except.ok (heap, Spec.Value.object (.tagged scalar.bits small)) =
        Except.ok (heap', value) := run
    have pairEq' : (heap, Spec.Value.object (.tagged scalar.bits small)) = (heap', value) := by
      injection pairEq
    have ⟨heapEq, valueEq⟩ := Prod.mk.inj pairEq'
    subst heap'
    subst value
    have taggedErased : (ImpureType.tagged == ImpureType.erased) = false := by decide
    have taggedVoid : (ImpureType.tagged == ImpureType.void) = false := by decide
    have taggedMatches :
        (ImpureType.tagged == ImpureType.tagged || ImpureType.tagged == ImpureType.tobject) = true := by
      decide
    simp [Spec.RC.HasType, Spec.checkedValue, Spec.ensure, Spec.RC.boxType, tagged,
      Spec.Value.matchesType,
      taggedErased, taggedVoid, taggedMatches]
    rfl
  · have source : Payload.source heap (.box scalar) =
        Except.ok (Spec.alloc heap (.boxed scalar)) := by
      unfold Payload.source
      simp only [tagged]
      rfl
    rw [source] at run
    have pairEq : Except.ok (Spec.alloc heap (.boxed scalar)) = Except.ok (heap', value) := run
    have pairEq' : Spec.alloc heap (.boxed scalar) = (heap', value) := by
      injection pairEq
    have ⟨heapEq, valueEq⟩ := Prod.mk.inj pairEq'
    subst heap'
    subst value
    have objectErased : (ImpureType.object == ImpureType.erased) = false := by decide
    have objectVoid : (ImpureType.object == ImpureType.void) = false := by decide
    have objectMatches :
        (ImpureType.object == ImpureType.object || ImpureType.object == ImpureType.tobject) = true := by
      decide
    simp [Spec.RC.HasType, Spec.checkedValue, Spec.ensure, Spec.RC.boxType, tagged,
      Spec.Value.matchesType,
      objectErased, objectVoid, objectMatches]
    rfl

theorem BoxOutputFits.not_erased_void
    {scalarType : ScalarType}
    {resultType : ImpureType}
    (fit : Spec.RC.fits (Spec.RC.boxType .bits32 scalarType) resultType) :
    resultType ≠ .erased ∧ resultType ≠ .void := by
  have alternatives : resultType = Spec.RC.boxType .bits32 scalarType ∨
      resultType = .tobject ∧ (Spec.RC.boxType .bits32 scalarType).isObjectField := by
    simp only [Spec.RC.fits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at fit
    exact fit
  rcases alternatives with same | ⟨same, _⟩
  · subst resultType
    cases scalarType <;> exact ⟨by decide, by decide⟩
  · subst resultType
    exact ⟨by decide, by decide⟩

/-- Decompose a successful checked source box into its scalar operand and
the precise tagged-or-heap payload semantics. `outputFits` is the local
Tier 1 `RC.fits` evidence, and ensures `checkedValue` keeps that payload. -/
theorem step_box
    (boxed : decl.value = .box type x)
    (outputType : ImpureType)
    (outputTypeEq : ImpureType.ofExpr? decl.type = some outputType)
    (outputFits : ∀ scalar, sc.get x = .ok (.scalar scalar) →
      Spec.RC.fits (Spec.RC.boxType .bits32 scalar.type) outputType)
    (annotation : ∀ scalar, sc.get x = .ok (.scalar scalar) →
      ImpureType.ofExpr? type = some (.scalar scalar.type))
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ scalar value,
      sc.get x = .ok (.scalar scalar) ∧
      ImpureType.ofExpr? type = some (.scalar scalar.type) ∧
      Payload.source st.rt.heap (.box scalar) = .ok (next.rt.heap, value) ∧
      next = { st with
        rt.heap := next.rt.heap
        control := .code (Spec.boundScope sc decl.fvarId value) tail } := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨declaredType, typeOfDecl, eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [boxed] at eval
  obtain ⟨operand, operandOk, eval⟩ := Spec.bind_ok eval
  cases operand with
  | scalar scalar =>
      have get : sc.get x = .ok (.scalar scalar) := operandOk
      have sameType : outputType = declaredType :=
        Option.some.inj (outputTypeEq.symm.trans (Spec.need_ok typeOfDecl))
      subst outputType
      have fit := outputFits scalar get
      have annotationEq := annotation scalar get
      obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
      by_cases tagged : scalar.type.boxIsTagged .bits32
      · simp only [tagged, ↓reduceIte] at eval
        obtain ⟨taggedValue, tagRun, eval⟩ := Spec.bind_ok eval
        obtain ⟨pair, pairRun, eval⟩ := Spec.bind_ok eval
        obtain ⟨heap, value⟩ := pair
        have pairRun' : (Except.ok (st.rt.heap, taggedValue) : Spec.Exec _) =
            Except.ok (heap, value) := by
          simpa only [pure, Except.pure] using pairRun
        have payload : Payload.source st.rt.heap (.box scalar) = .ok (heap, value) := by
          calc
            Payload.source st.rt.heap (.box scalar) = .ok (st.rt.heap, taggedValue) := by
              unfold Payload.source
              simp only [tagged, ↓reduceIte]
              rw [tagRun]
              rfl
            _ = .ok (heap, value) := pairRun'
        have typed := Payload.box_has_type payload
        have declared : Spec.RC.HasType value declaredType := Spec.RC.fits_sound fit typed
        have checked : Spec.checkedValue value declaredType = .ok value := declared
        simp only [Spec.continueLet, checked] at eval
        cases eval
        refine ⟨scalar, value, get, annotationEq, ?_, ?_⟩
        · simpa using payload
        · rfl
      · simp only [tagged] at eval
        obtain ⟨pair, pairRun, eval⟩ := Spec.bind_ok eval
        obtain ⟨heap, value⟩ := pair
        have pairRun' : (Except.ok (Spec.alloc st.rt.heap (.boxed scalar)) : Spec.Exec _) =
            Except.ok (heap, value) := by
          simpa only [pure, Except.pure] using pairRun
        have payload : Payload.source st.rt.heap (.box scalar) = .ok (heap, value) := by
          calc
            Payload.source st.rt.heap (.box scalar) = .ok (Spec.alloc st.rt.heap (.boxed scalar)) := by
              unfold Payload.source
              simp only [tagged]
              rfl
            _ = .ok (heap, value) := pairRun'
        have typed := Payload.box_has_type payload
        have declared : Spec.RC.HasType value declaredType := Spec.RC.fits_sound fit typed
        have checked : Spec.checkedValue value declaredType = .ok value := declared
        simp only [Spec.continueLet, checked] at eval
        cases eval
        refine ⟨scalar, value, get, annotationEq, ?_, ?_⟩
        · simpa using payload
        · rfl
  | object value => cases eval
  | erased => cases eval

/-- The box result type admitted by the same successful source step cannot
be erased or void. The only input premise is the Tier 1 `RC.fits` guard. -/
theorem step_box_output_not_erased_void
    (boxed : decl.value = .box type x)
    (outputType : ImpureType)
    (outputTypeEq : ImpureType.ofExpr? decl.type = some outputType)
    (outputFits : ∀ scalar, sc.get x = .ok (.scalar scalar) →
      Spec.RC.fits (Spec.RC.boxType .bits32 scalar.type) outputType)
    (annotation : ∀ scalar, sc.get x = .ok (.scalar scalar) →
      ImpureType.ofExpr? type = some (.scalar scalar.type))
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    outputType ≠ .erased ∧ outputType ≠ .void := by
  obtain ⟨scalar, _, get, _, _, _⟩ :=
    step_box boxed outputType outputTypeEq outputFits annotation ctrl step
  exact BoxOutputFits.not_erased_void (outputFits scalar get)

/-- A successful compiler result for a `.box` let has exactly one local read
followed by the selected boxing import. -/
private theorem abiKind_beq_true_of_ne (left right : AbiKind) (ne : left ≠ right) :
    (left != right) = true := by
  cases left <;> cases right <;>
    first
    | exact False.elim (ne rfl)
    | decide

theorem compiled_box
    (boxed : decl.value = .box type x)
    (compiled : compileLetValue ctx decl = .ok code) :
    ∃ scalarKind resultKind,
      getLocal ctx x = .ok (.localGet x, scalarKind) ∧
      checkedAbiKind type = .ok scalarKind ∧
      letValueKind decl = .ok resultKind ∧
      code = [.localGet x, .call (.runtime (.box scalarKind resultKind))] := by
  unfold compileLetValue at compiled
  rw [boxed] at compiled
  cases result : letValueKind decl with
  | error error => simp [result, Bind.bind, Except.bind] at compiled
  | ok resultKind =>
      simp only [result, Bind.bind, Except.bind] at compiled
      cases localResult : getLocal ctx x with
      | error error => simp [localResult] at compiled
      | ok pair =>
          obtain ⟨instruction, scalarKind⟩ := pair
          cases annotation : checkedAbiKind type with
          | error error => simp [localResult, annotation] at compiled
          | ok checkedKind =>
              by_cases sameKind : checkedKind = scalarKind
              · subst checkedKind
                have localGet : instruction = .localGet x := by
                  unfold getLocal at localResult
                  split at localResult <;> simp_all
                subst instruction
                have codeEq : code = [.localGet x,
                    .call (.runtime (.box scalarKind resultKind))] := by
                  simp [localResult, annotation,
                    pure, Except.pure] at compiled
                  exact compiled.symm
                refine ⟨scalarKind, resultKind, rfl, rfl, rfl, ?_⟩
                exact codeEq
              · have neq := abiKind_beq_true_of_ne checkedKind scalarKind sameKind
                simp [neq, localResult, annotation] at compiled

/-- The source scalar annotation selects the same ABI lane as the concrete
boxed-scalar decoder. -/
theorem checked_box_scalar_kind {scalar : Spec.ScalarValue .bits32}
    (annotation : ImpureType.ofExpr? type = some (.scalar scalar.type)) :
    checkedAbiKind type = .ok (boxKind scalar).abiKind := by
  have mapped := Fir.Wasm.abiKind?_eq_impureType_ofExpr? type
    (.scalar scalar.type) annotation
  have scalarKind : Fir.Wasm.impureTypeToAbiKind? (.scalar scalar.type) =
      some (boxKind scalar).abiKind := by
    cases scalar <;> rfl
  have abi : Fir.Wasm.abiKind? type = .ok (some (boxKind scalar).abiKind) := by
    rw [mapped, scalarKind]
  have abiPlain : Fir.Wasm.abiKind type = .ok (boxKind scalar).abiKind := by
    unfold Fir.Wasm.abiKind
    rw [abi]
    rfl
  unfold Fir.Wasm.checkedAbiKind
  rw [abiPlain]
  rfl

/-- The physical lane represented by a source scalar is exactly the payload
lane passed to the runtime boxing import. -/
theorem scalar_lane {addrMap : AddrMap} {concrete : ConcreteValue}
    {scalar : Spec.ScalarValue .bits32}
    (related : SpecValueRel addrMap concrete (.scalar scalar)) :
    concrete.toLaneValue = (boxInput scalar).lane := by
  cases related <;> rfl

end Fir.Wasm.Concrete.SpecHeap
