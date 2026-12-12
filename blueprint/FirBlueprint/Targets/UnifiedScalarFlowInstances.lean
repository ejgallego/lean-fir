import FirBlueprint.Targets.UnifiedScalarFlowParameters
import FirBlueprint.Targets.UnifiedScalarFlowExamples
import FirBlueprint.Targets.UnifiedKnownBoxParamCompiled
import FirBlueprint.Targets.UnifiedIncrementSequence

/-! Instances where the entry checker is exact. The ABI row is used
only alongside the physical argument relation in entry preservation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private boxedScalarKind? from FirTalos.ConcreteResolver
open private checkParameterBody_sound from FirBlueprint.Targets.UnifiedKnownBoxParam

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

open KnownBoxParam in
theorem of_parameter {parameter : LCNF.Param .impure} {body : LCNF.Code .impure}
    (pass : checkParameterBody parameter body = true) :
    checkEntry #[parameter] #[.uint64] body = true := by
  obtain ⟨spec, rfl, rfl⟩ := checkParameterBody_sound parameter pass
  simp [checkEntry, seeds, addParam, boxedScalarKind?, sourceBody, straight, direct,
    checkBody, checkLet, Static.checkValue, afterLet, spec.boxedValue, spec.resultValue,
    spec.resultType, boxFact, unboxOK, KnownBox.sameType, BoxedScalarKind.semanticType]

open KnownBoxParam in
theorem shadow :
    checkEntry #[parameter, wrongKindParameter] #[.uint64, .uint32] body = false ∧
    checkEntry #[wrongKindParameter, parameter] #[.uint32, .uint64] body = true := by
  cbv

open IncrementSequence in
private theorem chains (ns : List Nat) (tail : LCNF.Code .impure) :
    incrementChain ns tail = increments ⟨`boxed⟩ ns tail ∧ total ns = ns.sum := by
  induction ns <;> simp_all [incrementChain, increments, total]

open IncrementSequence in
private theorem line (ns : List Nat) : straight (body ns) = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp [body, Increment.boxDecl, straight, direct, incrementChain] at ih ⊢
    exact ih

open IncrementSequence in
theorem sequence_iff (ns : List Nat) :
    checkEntry (declaration ns).params #[.uint64] (body ns) = true ↔
      1 + total ns < UInt32.size := by
  have starts : seeds (declaration ns).params #[.uint64] = [(⟨`input⟩, .uint64)] := rfl
  have plain : checkBody .unknown (body ns) = true → 1 + total ns < UInt32.size := by
    cases ns with
    | nil => intro; decide
    | cons n ns =>
      simp [checkBody, body, incrementChain, afterLet, Increment.boxDecl, boxFact, checkInc]
  rw [checkEntry, line, Bool.true_and, starts, Bool.or_eq_true]
  have rewrite := chains ns (.return ⟨`boxed⟩)
  have seeded : checkBody (.scalar ⟨`input⟩ .uint64) (body ns) = true ↔
      1 + total ns < UInt32.size := by
    simp [body, checkBody, checkLet, Static.checkValue, Increment.boxDecl,
      afterLet, boxFact, KnownBox.sameType, BoxedScalarKind.semanticType, rewrite.1,
      rewrite.2, increments_iff (by decide : 1 < UInt32.size)]
  simp only [List.any_cons, List.any_nil, Bool.or_false, seeded]
  exact ⟨fun h => h.elim plain id, Or.inr⟩

open IncrementSequence in
theorem sequence_export (ns : List Nat) :
    ∃ symbolic target hosts,
      lowerSupported (program ns) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ((∀ payload, ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString
        Capacity.initial [.i64 payload]
        (RefinedReturnPost (Increment.finalRuntime payload (total ns)) Increment.pointer .tobject [])) ↔
          checkEntry (declaration ns).params #[.uint64] (body ns) = true) := by
  rw [sequence_iff]
  exact compiledBoundary ns


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
