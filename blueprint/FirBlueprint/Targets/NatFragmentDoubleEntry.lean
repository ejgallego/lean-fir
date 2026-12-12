import FirBlueprint.Targets.NatFragmentRebind
import FirBlueprint.Targets.NatFragmentPredictionPaid
import FirBlueprint.Targets.NatFragmentDouble
import FirBlueprint.Targets.NatFragmentProviderEntry

/-! A real partial entry. Doubling reads the first parameter only.
The second binding can be absent, regardless of the supplied Wasm slot. -/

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


namespace Double

def partialEnv (p : EntryProfile prog `twice) (n : Nat) : Env :=
  bind [] p.left.fvarId (immediateNaturalValue n)

def price (n : Nat) := if n ≤ 1073741823 then 0 else 40

theorem predict (p : EntryProfile prog `twice) {n : Nat} (fits : n ≤ maxImmediatePayload) :
    Body.predict? prog `twice {} (partialEnv p n) = some ⟨5, price n, n+n⟩ := by
  obtain ⟨_, _, _, arg⟩ := immediateNaturalInput .initial {} (initialWitness #[] #[]) n fits
  have got : decode? prog `twice {} (Body.left p (partialEnv p n)) (Body.right p (partialEnv p n)) =
      some (n,0) := by
    apply p.decode_iff.mpr
    rw [select, ite_eq_left (used p).1, select, ite_eq_right (used p).2]
    exact ⟨by simpa [Body.left, Body.argument, partialEnv, Fir.LeanIR.Impure.bind, lookup] using arg,
      .tagged 0⟩
  have fuel : 6 = advances p.code + 2 := (Source.ofProfile p).fuel
  have plan : formula prog `twice = ⟨⟨2,0,0⟩, [⟨2,0,0⟩]⟩ := rfl
  have width : (naturalLimbs (n+n)).length = 1 := by
    have pos := width_pos (n+n)
    have le := (width_bound (a := n+n) (width := 1) (by decide)).mpr
      (by unfold maxImmediatePayload at fits; rw [Nat.pow_one]; unfold UInt64.size; omega)
    omega
  rw [Body.predict_eq p, got, plan]
  simp [Formula.bytes, Form.atPair, Nat.two_mul, price_eq, width, price, maxImmediatePayload]
  split_ifs <;> omega

theorem partialInvocation :
    ∃ p : EntryProfile prog `twice, ∃ sym target hosts ctx fn,
      lowerSupported prog = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ spec : ConcreteSupportedExport prog ctx p.code sym fn target hosts (`twice).toString,
      ∀ n ≤ maxImmediatePayload, ∃ l, ∀ ignored : Wasm.Value,
        let st := initialStore sym target.wasmModule Provider.handler
        let args := [ignored, physicalOfLane (.word32 l)]
        lookup (partialEnv p n) p.right.fvarId = none ∧
        LCNFEntryCondition spec Provider.addOnly [] (price n) {} (partialEnv p n) st
          (Provider.witness sym) args ∧
        ∃ final value,
          Body.Exact Provider.addOnly (sourceCodeState ctx {} (partialEnv p n) p.code)
            ⟨5, price n, n+n⟩ final value ∧
          Provider.Decoded target hosts `twice st args (ReturnedObservation final value) value (n+n) := by
  obtain ⟨p, sym, target, hosts, ctx, fn, low, valid, ad, res, spec, _, _, caches, calls⟩ :=
    Provider.compile source canonical
  refine ⟨p, _, _, _, _, _, low, valid, ad, res, spec, ?_⟩
  intro n fits
  have room : heapBase + price n ≤ wordModulus := by unfold price; split <;> decide
  obtain ⟨_, _, _, _, entry, _⟩ := calls n 0 (price n) fits (by decide) room
  obtain ⟨l, _, repr, _⟩ := immediateNaturalInput .initial {} (Provider.witness sym) n fits
  refine ⟨l, fun ignored => ?_⟩
  have only : Body.ParametersOnly p (partialEnv p n) := by
    intro id value read
    simp [partialEnv, Fir.LeanIR.Impure.bind, lookup] at read
    left
    exact congrArg FVarId.mk read.1.symm
  have absent : lookup (partialEnv p n) p.right.fvarId = none := by
    simp [partialEnv, Fir.LeanIR.Impure.bind, lookup, Ne.symm p.different]
  have slots : Body.Slots p (partialEnv p n) (Provider.witness sym)
      (physicalOfLane (.word32 l)) ignored := by
    refine ⟨fun v read => ?_, fun _ read => by rw [absent] at read; contradiction⟩
    simp [partialEnv, Fir.LeanIR.Impure.bind, lookup] at read
    subst v
    exact ⟨l, rfl, repr⟩
  have frame := (Body.rebind p spec entry only).mpr slots
  obtain ⟨_, _, exactRun, _, decoded⟩ := Body.prediction source canonical spec caches
    Provider.addition (Body.included Provider.implements) frame (predict p fits)
  exact ⟨absent, frame, _, _, exactRun, decoded (Nat.le_refl _)⟩

end Double

end FirBlueprint.Targets.NatFragment
