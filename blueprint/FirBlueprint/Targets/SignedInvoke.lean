import FirBlueprint.Targets.SignedBudget

/-! A successful validation input suffices to determine the exact
invocation outcome on related physical arguments. -/

open private validationExternals from Fir.Validation.LCNF

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


variable {w : RefinementWitness} {creq : ConcreteExternalRequest}
  {before : ConcreteRuntimeState} {op : Op} {reserve : Nat}

theorem reusable (req : ExternalRequest) (rt : RuntimeState) (z : Int) :
    Argument (semanticExternalRuntimeAfter req rt (response rt z)) (response rt z).value z := by
  cases h : tag? z with
  | none =>
    rw [response, h]
    exact .heap rt.nextLocation (semanticIntegerCell z) z
      (by simp [getLiveCell, semanticExternalRuntimeAfter, semanticIntegerExternalResponse,
        semanticIntegerResult, findCell?, semanticIntegerCell]) rfl
  | some n =>
    rw [tagged _ h]
    have round := (payloadBound h).2
    have pair := tag_iff.mp h
    have arg := Argument.tag (rt := semanticExternalRuntimeAfter req rt (response rt z))
      (UInt64.ofNat n) (by rw [round]; exact pair.1)
    rw [round, pair.2, tagged _ h] at arg
    exact arg

def Paid (creq : ConcreteExternalRequest) (before : ConcreteRuntimeState)
    (w : RefinementWitness) (req : ExternalRequest) (rt : RuntimeState) (z : Int)
    (reserve : Nat) : Prop :=
  ∃ heap word next,
    let result := concreteIntegerExternalResponse before heap word
    allocate before.heap z = .ok (heap,word) ∧
    provider.invoke creq before = .ok (before.applyExternalResponse creq result, .word32 word) ∧
    ConcretePureExternalPost before w next rt creq req result (response rt z) ∧
    ClosureAllocationsPersistent w next ∧
    heap.AddressSpaceBudget (reserve - bytes z) ∧
    heap.heapCursor = before.heap.heapCursor + bytes z ∧ read heap (.word32 word) = .ok z

theorem invoke (rel : ConcreteRuntimeRel before w rt)
    (related : ConcreteExternalRequestRel w creq req) (kind : creq.resultKind = .tobject)
    (name : req.name = op.name) (input : Inputs rt op req.args.toList z)
    (budget : before.heap.AddressSpaceBudget reserve) (fits : bytes z ≤ reserve) :
    Paid creq before w req rt z reserve := by
  have called : source.call req rt = .ok (response rt z) :=
    source_iff.mpr ⟨op,name,z,input,rfl⟩
  have arg := reusable req rt z
  unfold Paid
  unfold bytes at fits ⊢
  unfold response at called arg ⊢
  cases h : tag? z with
  | none =>
    rw [h] at fits called arg
    obtain ⟨heap, word, made, ran, _, post, left⟩ :=
      rel.invoke_pure_integer_result_refines_of_budget (value := z) integer related kind called budget fits
    have eq : allocate before.heap z = .ok (heap, word) := by simp only [allocate, h, made]
    refine ⟨heap, word, _, eq, ran, post, ClosureAllocationsPersistent.bindInteger _ _ _ _,
      left, ?_, read_refines post.runtime.heap post.value arg⟩
    have c := cursor rel.heap.frontier eq
    rwa [bytes, h] at c
  | some n =>
    rw [h] at fits called arg
    obtain ⟨heap, word, next, made, ran, _, post, left, keep⟩ :=
      FirTalos.Concrete.ConcreteRuntimeRel.invoke_pure_natural_result_refines_of_budget
        (value := n) rel natural related kind called budget fits
    have eq : allocate before.heap z = .ok (heap, word) := by simp only [allocate, h, made]
    refine ⟨heap, word, next, eq, ran, post, keep, left, ?_, read_refines post.runtime.heap post.value arg⟩
    exact NatAddRun.cursor rel.heap.frontier made

theorem boundary (rel : ConcreteRuntimeRel before w rt)
    (related : ConcreteExternalRequestRel w creq req) (kind : creq.resultKind = .tobject)
    (name : req.name = op.name) (called : validationExternals.call req rt = .ok res)
    (valid : before.heap.AddressSpaceBudget 0) :
    ∃ z, Inputs rt op req.args.toList z ∧ response rt z = res ∧
      (before.heap.heapCursor + bytes z ≤ wordModulus ↔
        ∃ v, provider.invoke creq before = .ok v) ∧
      (∀ reserve, before.heap.AddressSpaceBudget reserve → bytes z ≤ reserve →
        Paid creq before w req rt z reserve) ∧
      (wordModulus < before.heap.heapCursor + bytes z →
        provider.invoke creq before = .error (.target (failed before.heap z))) := by
  obtain ⟨z, input, rfl⟩ := (validation_iff name).mp called
  have fail : wordModulus < before.heap.heapCursor + bytes z →
      provider.invoke creq before = .error (.target (failed before.heap z)) := by
    intro short
    have err := exhausted (z := z) rel.heap.frontier valid (fun b => Nat.not_le.mpr short b.2)
    simp [ConcreteExternalImpl.invoke, handler rel related name input, err, Bind.bind, Except.bind]
  refine ⟨z, input, rfl, ⟨?_, ?_⟩, fun _ => invoke rel related kind name input, fail⟩
  · intro fits
    obtain ⟨_, _, _, _, ran, _⟩ :=
      invoke rel related kind name input (reserve := bytes z) ⟨valid.1, fits⟩ (Nat.le_refl _)
    exact ⟨_, ran⟩
  · rintro ⟨_, ran⟩
    exact Nat.le_of_not_gt fun short => by rw [fail short] at ran; contradiction

end FirBlueprint.Targets.Signed
