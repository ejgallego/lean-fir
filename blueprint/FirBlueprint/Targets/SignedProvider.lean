import FirBlueprint.Targets.SignedArguments

/-! A restricted validation dispatcher and an executable concrete
provider. The response and price branch on exactly the same payload. -/

open private validationExternals from Fir.Validation.LCNF

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


variable {w : RefinementWitness} {creq : ConcreteExternalRequest}
  {before : ConcreteRuntimeState} {op : Op} {after : MemoryState} {word : Word32}

def lookup? (name : Name) : Option Op :=
  if name = ``Int.ofNat then some .ofNat
  else if name = ``Int.neg then some .neg
  else if name = ``Int.add then some .add
  else if name = ``Int.sub then some .sub
  else none

theorem lookup_iff {name : Name} : lookup? name = some op ↔ name = op.name := by
  constructor
  · intro found
    unfold lookup? at found
    split_ifs at found <;> cases found <;> assumption
  · rintro rfl
    cases op <;> rfl

def source : ExternalImpl where
  call req rt :=
    match lookup? req.name with
    | some _ => validationExternals.call req rt
    | none => rejectExternals.call req rt

def contract (req : ExternalRequest) (rt : RuntimeState) (res : ExternalResponse) : Prop :=
  ∃ op : Op, req.name = op.name ∧ ∃ z, Inputs rt op req.args.toList z ∧ response rt z = res

theorem source_iff : source.call req rt = .ok res ↔ contract req rt res := by
  constructor
  · unfold source
    dsimp only
    cases h : lookup? req.name with
    | none => simp [rejectExternals]
    | some op =>
      have named := lookup_iff.mp h
      exact fun ok => ⟨op, named, (validation_iff named).mp ok⟩
  · rintro ⟨op, named, result⟩
    simpa [source, lookup_iff.mpr named] using (validation_iff named).mpr result

theorem implements : source.Implements contract := fun _ _ _ ok => source_iff.mp ok

def bytes (z : Int) : Nat :=
  match tag? z with
  | none => integerAllocationBytes z
  | some n => naturalAllocationBytes n

def allocate (heap : MemoryState) (z : Int) : Except ConcreteError (MemoryState × Word32) :=
  match tag? z with
  | none => allocateInteger heap z
  | some n => allocateNatural heap n

def provider : ConcreteExternalImpl where
  call req before := do
    let some op := lookup? req.name | rejectExternalImpl.call req before
    let z ← op.physical req before
    let (heap, word) ← allocate before.heap z
    return concreteIntegerExternalResponse before heap word

theorem handler (rel : ConcreteRuntimeRel before w rt)
    (related : ConcreteExternalRequestRel w creq req) (name : req.name = op.name)
    (input : Inputs rt op req.args.toList z) :
    provider.call creq before = (do
      let (heap, word) ← allocate before.heap z
      return concreteIntegerExternalResponse before heap word) := by
  simp [provider, lookup_iff.mpr (related.name.trans name), physical_eq rel related input,
    Bind.bind, Except.bind]

theorem separate (rt : RuntimeState) (z : Int) (n : Nat) :
    semanticIntegerExternalResponse rt z ≠ semanticNaturalExternalResponse rt n := by
  intro eq
  by_cases tagged : n ≤ maxTaggedPayload
  · have values := congrArg ExternalResponse.value eq
    simp [semanticNaturalExternalResponse, semanticIntegerExternalResponse, literal, tagged] at values
  · have heaps := congrArg ExternalResponse.heap eq
    simp [semanticNaturalExternalResponse, semanticIntegerExternalResponse, semanticIntegerResult,
      literal, tagged, alloc] at heaps
    cases heaps

theorem integer : provider.IntegerResultRefines source := by
  intro before w rt req src z heap word rel related called paid
  obtain ⟨op, name, i, input, eq⟩ := implements _ _ _ called
  rw [handler rel related name input]
  unfold response at eq
  cases h : tag? i with
  | some n => rw [h] at eq; exact (separate rt z n eq.symm).elim
  | none =>
    rw [h] at eq
    have same := congrArg ExternalResponse.heap eq
    simp [semanticIntegerExternalResponse, semanticIntegerResult, semanticIntegerCell] at same
    subst z
    simp only [allocate, h, paid]
    rfl

theorem natural : FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines provider source := by
  intro before w rt req src n heap word rel related called paid
  obtain ⟨op, name, i, input, eq⟩ := implements _ _ _ called
  rw [handler rel related name input]
  unfold response at eq
  cases h : tag? i with
  | none => rw [h] at eq; exact (separate rt i n eq).elim
  | some k =>
    rw [h] at eq
    cases NatFragment.Provider.responseInj eq
    simp only [allocate, h, paid]
    rfl

theorem scalar : FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines provider source := by
  intro before w rt req src scalar rel related called
  obtain ⟨op, name, i, input, eq⟩ := implements _ _ _ called
  have values := congrArg ExternalResponse.value eq
  cases h : tag? i with
  | none =>
    cases scalar <;> simp [response, h, semanticIntegerExternalResponse, semanticScalarExternalResponse,
      BoxedScalar.semanticValue] at values
  | some k =>
    rw [tagged _ h] at values
    cases scalar <;> simp [semanticScalarExternalResponse, BoxedScalar.semanticValue] at values

end FirBlueprint.Targets.Signed
