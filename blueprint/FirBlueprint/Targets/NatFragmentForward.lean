import FirBlueprint.Targets.NatFragmentDomain
import FirBlueprint.Targets.NatFragmentMultiStep

/-! A malformed argument can acquire meaning between entry and first
use. The initial heap itself is empty and satisfies the cursor invariant. -/

open private a b one total parameter binding plus multiStepEntry from FirBlueprint.Targets.NatFragmentMultiStep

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


namespace Forward

def large := 2 ^ 63

private def body : LCNF.Code .impure :=
  .let (binding one (.lit (.nat large))) <|
    .let (binding total (plus a one)) (.return total)

private def entry : LCNF.Decl .impure :=
  { multiStepEntry with name := `forward, value := .code body }

noncomputable def prog : Fir.LeanIR.ImpureProgram :=
  { natAddProgram with decls := #[natAddExternalDeclaration, entry] }

theorem source : SourceProgram prog `forward := by
  apply Or.inr
  refine ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, ?_, natAddSourcePair.2.2.2.2.2.2.2.2.2.2⟩
  exact ⟨rfl, rfl, by decide, checkSourceCode_sound _ _ _ (by decide)⟩

theorem canonical : CanonicalTObjectProgram prog := by
  apply Or.inr
  refine ⟨rfl, rfl, ?_, natAddCanonicalTObjectPair.2.2.2.1, ?_, natAddCaptureBody.2.2.2⟩
  · intro param member
    change param ∈ [parameter a, parameter b] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · exact .letBind rfl (.letBind rfl (.ret _))

def future : Value := .object (.heap ({} : RuntimeState).nextLocation)
def zero : Value := .object (.tagged 0)

def finish : RuntimeState :=
  additionRuntime (literal {} (.nat large)).1 future future (large + large)

def result := (literal (literal {} (.nat large)).1 (.nat (large + large))).2

theorem rejected :
    Below {} ∧ ¬ Earlier {} future ∧ decode? prog `forward {} future zero = none ∧
    ∀ st w, LiveHeapRel st w {} → ∀ lane, ¬ ValueRel w .tobject lane future := by
  have bad : ¬ Earlier {} future := fun h => Nat.lt_irrefl _ (h _ rfl)
  exact ⟨(by intro l c eq; cases eq), bad, rfl, fun _ _ rel _ repr => bad (earlier_of_related rel repr)⟩

theorem returns :
    runProgram 7 validationExternals prog `forward #[future, zero] {} =
      .done (ReturnedObservation finish result) ∧ NatArgument finish result (2 ^ 64) := by
  constructor
  · obtain ⟨p⟩ := entryProfile source canonical
    have entryStep : executeStep validationExternals (initialState prog `forward #[future, zero] {}) =
        .next (bodyState prog {} (Fir.LeanIR.Impure.bind
          (Fir.LeanIR.Impure.bind [] a future) b zero) body) := rfl
    have arg : NatArgument (literal {} (.nat large)).1 future large := literalNatArgument {} large
    have steps : ExecEvaluates validationExternals (initialState prog `forward #[future, zero] {})
        (ReturnedObservation finish result) := by
      apply prependStep entryStep
      apply prependStep (literalBodyStep (natural := large) (decl := binding one (.lit (.nat large))) rfl)
      apply additionBodySteps p (left := a) (right := one) rfl rfl rfl arg arg
      exact returnBody rfl
    obtain ⟨fuel, done⟩ := SourceFuel.evaluates_iff_eventually_done.mp steps
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, spec, named, _, admits⟩ :=
      natFragmentAdmission source canonical
    have found := spec.sourceDeclarationFound
    rw [named] at found
    have decl : spec.sourceDeclaration = entry := Option.some.inj (found.symm.trans rfl)
    have val := spec.sourceDeclarationBody
    rw [decl] at val
    change LCNF.DeclValue.code body = _ at val
    have path := (admits (runtime := {}) (u := future) (v := zero) (done fuel (Nat.le_refl _)) (result := result) rfl).1
    rw [← LCNF.DeclValue.code.inj val] at path
    exact (path _).mpr (by decide)
  exact .heap _ { object := .natural (2 ^ 64) } _ rfl rfl

end Forward

end FirBlueprint.Targets.NatFragment
