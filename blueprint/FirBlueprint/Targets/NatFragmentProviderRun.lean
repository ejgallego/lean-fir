import FirBlueprint.Targets.NatFragmentProviderFrame
import FirBlueprint.Targets.NatFragmentFuel

/-! Match the source formula to the selected body, then use the
entry's own reserve to obtain a decoded run at every positive depth. -/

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


theorem bodyMeasure {rt' : RuntimeState} (p : EntryProfile program entryName)
    (context : ctx.program = program)
    (eval : EvaluatesFormula program entryName rt u v a b rt' answer) :
    SourceMeter.measure validationExternals localCharge? (advances p.code + 1)
      (sourceCodeState ctx rt (inputs p u v) p.code) =
      some (.done (ReturnedObservation rt' answer), (formula program entryName).bytes a b) := by
  have count : neededFuel program entryName = advances p.code + 2 := (Source.ofProfile p).fuel
  have paid := (eval.2 _).2.mpr count.le
  unfold measuredProgram at paid
  rw [SourceMeter.measure, enteredBody p] at paid
  have start : localCharge? (initialState program entryName #[u,v] rt) = some 0 := rfl
  have eq : sourceCodeState ctx rt (inputs p u v) p.code =
      bodyState program rt (inputs p u v) p.code := by
    simp [sourceCodeState, bodyState, context]
  rw [eq]
  cases h : SourceMeter.measure validationExternals localCharge? (advances p.code + 1)
      (bodyState program rt (inputs p u v) p.code) with
  | none => simp [start, h] at paid
  | some pair =>
    obtain ⟨out, bytes⟩ := pair
    simpa [start, h] using paid

def Decoded (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (name : Name)
    (st : Wasm.Store Host) (parameters : List Wasm.Value) (obs : Observation) (answer : Value)
    (n : Nat) : Prop :=
  ∃ idx final results last,
    target.wasmModule.findExport name.toString = some idx ∧
    obs = ReturnedObservation final answer ∧
    RefinedReturnPost final answer .tobject [] last results ∧
    NatAddRun.read? last results = some n ∧
    ∀ gas, Wasm.run gas target.wasmModule idx st parameters hosts.env =
      .Success results last ↔ 0 < gas

theorem invoke (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (entry : LCNFEntryCondition spec addOnly [] reserve rt (inputs p u v) st w parameters)
    (below : Below rt) (left : NatArgument rt u a) (right : NatArgument rt v b) :
    ∃ final value, EvaluatesFormula program entryName rt u v a b final value ∧
      (ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts addOnly →
        (formula program entryName).bytes a b = 0) ∧
      ((formula program entryName).bytes a b ≤ reserve →
        Decoded target hosts entryName st parameters (ReturnedObservation final value) value
          ((formula program entryName).answer.atPair a b)) := by
  obtain ⟨final, value, eval⟩ := p.evaluatesFormula below left right
  have measured := bodyMeasure p spec.contextProgram eval
  obtain ⟨price, cost, free, returns⟩ := Source.paidReturn source canonical spec caches addition entry
    (run_done_sound _ _ _ _ (SourceMeter.run_eq measured)) rfl
  have samePrice : price = (formula program entryName).bytes a b :=
    congrArg Prod.snd (Option.some.inj (cost.symm.trans measured))
  subst price
  refine ⟨final, value, eval, free, fun enough => ?_⟩
  obtain ⟨last, same, idx, found, threshold, successes⟩ := returns enough
  obtain ⟨results, store, ran, post⟩ := successes (threshold + 1) (by omega)
  rw [(Source.uniqueRow p spec.toConcreteSupportedFunction).1] at post
  have out := NatArgument.transportHeap (after := last) eval.1 (congrArg Observation.heap same.symm)
  refine ⟨idx, last, results, store, found, same, post, decodedFormula out post, ?_⟩
  rintro (_ | gas)
  · exact iff_of_false ((p.oneFuel lower adapt found st parameters hosts.env 0).2 _ _) (by decide)
  · rw [(p.oneFuel lower adapt found st parameters hosts.env gas).1,
      ← (p.oneFuel lower adapt found st parameters hosts.env threshold).1]
    exact iff_of_true ran (by omega)

end Provider

end FirBlueprint.Targets.NatFragment
