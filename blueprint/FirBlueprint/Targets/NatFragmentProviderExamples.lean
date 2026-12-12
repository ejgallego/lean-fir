import FirBlueprint.Targets.NatFragmentProviderEntry
import FirBlueprint.Targets.NatFragmentLimit

/-! The reserve is spent in a real entry for the captured addition
and for a body with three separate target promotions. -/

open private multiStepSource multiStepCanonical from FirBlueprint.Targets.NatFragmentMultiStep
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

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

variable {reserve a b : Nat} {u v : Value} {l r : Word32} {hosts : ResolvedHosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {parameters : List Wasm.Value}


def Paid (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (a b fuel bytes result : Nat) : Prop :=
  ∃ p : EntryProfile program entryName, ∃ sym target hosts ctx fn,
    lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
    FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
    ¬ ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts addOnly ∧
    ∃ spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString,
    ∃ l r final value, LCNFEntryCondition spec addOnly [] bytes {}
      (inputs p (immediateNaturalValue a) (immediateNaturalValue b))
      (initialStore sym target.wasmModule handler) (witness sym) (stack l r) ∧
    (∀ k, measuredProgram k program entryName #[immediateNaturalValue a, immediateNaturalValue b] {} =
      some (.done (ReturnedObservation final value), bytes) ↔ fuel ≤ k) ∧
    Decoded target hosts entryName (initialStore sym target.wasmModule handler) (stack l r)
      (ReturnedObservation final value) value result

theorem paid {fuel bytes result : Nat}
    (source : SourceProgram program entryName) (canonical : CanonicalTObjectProgram program)
    (left : a ≤ maxImmediatePayload) (right : b ≤ maxImmediatePayload)
    (count : neededFuel program entryName = fuel)
    (cost : (formula program entryName).bytes a b = bytes)
    (answer : (formula program entryName).answer.atPair a b = result)
    (positive : 0 < bytes) (space : heapBase + bytes ≤ wordModulus) :
    Paid program entryName a b fuel bytes result := by
  obtain ⟨p, sym, target, hosts, ctx, fn, lower, valid, adapt, resolve, spec, _, _, _, calls⟩ :=
    compile source canonical
  obtain ⟨l, r, final, value, entry, eval, free, returns⟩ := calls a b bytes left right space
  refine ⟨p, sym, target, hosts, ctx, fn, lower, valid, adapt, resolve,
    fun law => (Nat.ne_of_gt positive) (cost.symm.trans (free law)), spec,
    l, r, final, value, entry, fun k => ?_, ?_⟩
  · rw [← count, ← cost]
    exact (eval.2 k).2
  · rw [← answer]
    exact returns cost.le

theorem promotedAdd :
    Paid natAddProgram ``sourceNatAdd 2147483647 1 6 40 2147483648 := by
  exact paid natAddSourceProgram natAddCanonicalTObjectProgram (by decide) (by decide)
    rfl rfl rfl (by decide) (by decide)

theorem promotedMulti :
    Paid multiStepProgram `natFragmentMultiStep 2147483647 2147483647 13 120 6442450942 := by
  exact paid multiStepSource multiStepCanonical (by decide) (by decide)
    Multi.exactPlan.2 (by rw [Multi.exactPlan.1]; decide) rfl (by decide) (by decide)

end Provider

end FirBlueprint.Targets.NatFragment
