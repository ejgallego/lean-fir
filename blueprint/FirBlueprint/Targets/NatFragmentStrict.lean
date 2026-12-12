import FirBlueprint.Targets.NatFragmentProviderFrame

/-! The universal law ranges over requests beyond the generated ABI.
A strict kind check is enough to separate it from the import-local law. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Provider

def wrongResult (word : Word32) : ConcreteExternalRequest where
  name := ``Nat.add
  paramTypes := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
  resultType := LCNF.ImpureType.tobject
  paramKinds := #[.tobject, .tobject]
  resultKind := .uint64
  args := #[.word32 word, .word32 word]

theorem wrongRelated {word : Word32} {w : RefinementWitness}
    (value : ValueRel w .tobject (.word32 word) (immediateNaturalValue 0)) :
    ConcreteExternalRequestRel w (wrongResult word)
      (additionRequest (immediateNaturalValue 0) (immediateNaturalValue 0)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i kind lane arg k read h
  change #[immediateNaturalValue 0, immediateNaturalValue 0][i]? = some arg at h
  match i with
  | 0 | 1 =>
    simp [wrongResult] at k read h
    subst kind lane arg
    exact value
  | i + 2 => simp at h

theorem strictFails {impl : ExternalImpl} (provider : Source.ProvidesAdd impl) :
    ¬ FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines natAddProvider impl := by
  intro law
  obtain ⟨word, allocated, repr, arg⟩ := immediateNaturalInput .initial {}
    (initialWitness #[] #[]) 0 (by decide)
  have both : NatAddInputs (additionRequest (immediateNaturalValue 0) (immediateNaturalValue 0))
      {} 0 0 := ⟨rfl, _, _, rfl, arg, arg⟩
  have wrong := law (ConcreteRuntimeRel.moduleInitial #[] #[] [])
    (wrongRelated repr) (provider both) allocated
  cases wrong

end Provider

end FirBlueprint.Targets.NatFragment
