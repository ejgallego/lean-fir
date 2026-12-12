import FirBlueprint.Targets.SignedSite

/-! The review case Int.ofNat 0, the promoted representation of
negative one, and both endpoints of the signed tag interval. -/

open private validationExternals from Fir.Validation.LCNF
open Lean.Compiler

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


variable {w : RefinementWitness} {creq : ConcreteExternalRequest}
  {before : ConcreteRuntimeState} {op : Op} {reserve : Nat}

def unary (op : Op) (v : Value) : ExternalRequest :=
  { name := op.name, args := #[v], paramTypes := #[LCNF.ImpureType.tobject]
    resultType := LCNF.ImpureType.tobject }

def physical (op : Op) (v : LaneValue) : ConcreteExternalRequest :=
  { name := op.name, args := #[v], paramTypes := #[LCNF.ImpureType.tobject]
    resultType := LCNF.ImpureType.tobject, paramKinds := #[.tobject], resultKind := .tobject }

theorem unaryRel {lane : LaneValue} (op : Op) (repr : ValueRel w .tobject lane val) :
    ConcreteExternalRequestRel w (physical op lane) (unary op val) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro (_|i) kind l v k a b
  · simp [physical, unary] at k a b
    subst kind l v
    exact repr
  · simp [physical] at k

theorem zero (rel : ConcreteRuntimeRel before w rt) (ok : before.heap.AddressSpaceBudget 0) :
    let req := unary .ofNat (.object (.tagged 0))
    let word := Word32.encodeImmediate 0 (by decide)
    let creq := physical .ofNat (.word32 word)
    validationExternals.call req rt = .ok (response rt 0) ∧
    response rt 0 = {
      value := .object (.tagged 0), heap := rt.heap, nextLocation := rt.nextLocation, world := rt.world } ∧
    (¬∃ i, response rt 0 = semanticIntegerExternalResponse rt i) ∧
    bytes 0 = 0 ∧ integerAllocationBytes 0 = 40 ∧
    provider.call creq before = .ok (concreteIntegerExternalResponse before before.heap word) ∧
    Paid creq before w req rt 0 0 := by
  refine ⟨rfl,rfl,mt (matches_iff rt 0).mp (fun h => h (by unfold small; decide)),
    rfl,by rw [integerAllocationBytes, naturalLimbs]; rfl,rfl,?_⟩
  exact invoke rel (unaryRel .ofNat (.tobject (.tagged (.immediate 0 (by decide))))) rfl rfl
    (.ofNat (.tagged 0)) ok (Nat.le_refl _)

theorem negativeOne (rel : ConcreteRuntimeRel before w rt)
    (budget : before.heap.AddressSpaceBudget 40) :
    let req := unary .neg (.object (.tagged 1))
    let creq := physical .neg (.word32 (Word32.encodeImmediate 1 (by decide)))
    validationExternals.call req rt = .ok (response rt (-1)) ∧
    response rt (-1) = {
      value := .object (.tagged 4294967295), heap := rt.heap
      nextLocation := rt.nextLocation, world := rt.world } ∧
    bytes (-1) = 40 ∧ Paid creq before w req rt (-1) 40 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact invoke rel (unaryRel .neg (.tobject (.tagged (.immediate 1 (by decide))))) rfl rfl
    (.neg (.tag 1 (by decide))) budget (Nat.le_refl _)

theorem endpoints (rt : RuntimeState) :
    response rt (-2147483648) = semanticNaturalExternalResponse rt 2147483648 ∧
    response rt 2147483647 = semanticNaturalExternalResponse rt 2147483647 ∧
    response rt (-2147483649) = semanticIntegerExternalResponse rt (-2147483649) ∧
    response rt 2147483648 = semanticIntegerExternalResponse rt 2147483648 ∧
    bytes (-2147483648) = 40 ∧ bytes 2147483647 = 0 ∧
    bytes (-2147483649) = 40 ∧ bytes 2147483648 = 40 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change integerAllocationBytes (-2147483649) = 40
    rw [integerAllocationBytes, naturalLimbs]
    rfl
  · change integerAllocationBytes 2147483648 = 40
    rw [integerAllocationBytes, naturalLimbs]
    rfl

end FirBlueprint.Targets.Signed
