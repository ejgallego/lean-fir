import FirBlueprint.Targets.NatFragmentProviderFrame
import FirBlueprint.Targets.NatFragmentBudget
import FirBlueprint.Targets.NatFragmentFuel
import FirBlueprint.Targets.RootedSpineZero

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

theorem decodePaid {impl : ExternalImpl} {facts : ReuseCapacityFacts} {final : RuntimeState}
    (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (provider : Source.ProvidesAdd impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (arg : NatArgument final answer ((formula program entryName).answer.atPair a b))
    (measured : SourceMeter.measure validationExternals localCharge? (advances p.code + 1)
      (sourceCodeState ctx rt env p.code) =
      some (.done (ReturnedObservation final answer), (formula program entryName).bytes a b))
    (enough : (formula program entryName).bytes a b ≤ reserve) :
    Decoded target hosts entryName st parameters (ReturnedObservation final answer) answer
      ((formula program entryName).answer.atPair a b) := by
  obtain ⟨price, cost, returns⟩ := Source.paidReturn source canonical spec caches provider entry
    (run_done_sound _ _ _ _ (SourceMeter.run_eq measured)) rfl
  have samePrice : price = (formula program entryName).bytes a b :=
    congrArg Prod.snd (Option.some.inj (cost.symm.trans measured))
  subst price
  obtain ⟨last, same, idx, found, threshold, successes⟩ := returns enough
  obtain ⟨results, store, ran, post⟩ := successes (threshold + 1) (by omega)
  rw [(Source.uniqueRow p spec.toConcreteSupportedFunction).1] at post
  have out := NatArgument.transportHeap (after := last) arg (congrArg Observation.heap same.symm)
  refine ⟨idx, last, results, store, found, same, post, decodedFormula out post, ?_⟩
  rintro (_ | gas)
  · exact iff_of_false ((p.oneFuel spec.lowered spec.adapted found st parameters hosts.env 0).2 _ _) (by decide)
  · rw [(p.oneFuel spec.lowered spec.adapted found st parameters hosts.env gas).1,
      ← (p.oneFuel spec.lowered spec.adapted found st parameters hosts.env threshold).1]
    exact iff_of_true ran (by omega)

/-- Retained conjunction form for non-leased `NatFragmentPredictionPaid`;
paid callers use `decodePaid` directly. -/
theorem decodeBody {impl : ExternalImpl} {facts : ReuseCapacityFacts} {final : RuntimeState}
    (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (provider : Source.ProvidesAdd impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (arg : NatArgument final answer ((formula program entryName).answer.atPair a b))
    (measured : SourceMeter.measure validationExternals localCharge? (advances p.code + 1)
      (sourceCodeState ctx rt env p.code) =
      some (.done (ReturnedObservation final answer), (formula program entryName).bytes a b)) :
    (ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl →
      (formula program entryName).bytes a b = 0) ∧
    ((formula program entryName).bytes a b ≤ reserve →
      Decoded target hosts entryName st parameters (ReturnedObservation final answer) answer
        ((formula program entryName).answer.atPair a b)) := by
  refine ⟨fun law => ?_, decodePaid source canonical p spec caches provider entry arg measured⟩
  obtain ⟨_, price, path, _, cost⟩ := Source.bodyRoute p provider spec.toConcreteSupportedFunction
    (run_done_sound _ _ _ _ (SourceMeter.run_eq measured)) rfl
  have samePrice : price = (formula program entryName).bytes a b :=
    congrArg Prod.snd (Option.some.inj (cost.symm.trans measured))
  exact samePrice ▸ Rooted.spineExport_zero_of_uniform spec caches entry path law

theorem invoke (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (entry : LCNFEntryCondition spec addOnly [] reserve rt (inputs p u v) st w parameters)
    (below : Below rt) (left : NatArgument rt u a) (right : NatArgument rt v b) :
    ∃ final value, EvaluatesFormula program entryName rt u v a b final value ∧
      ((formula program entryName).bytes a b ≤ reserve →
        Decoded target hosts entryName st parameters (ReturnedObservation final value) value
          ((formula program entryName).answer.atPair a b)) := by
  obtain ⟨final, value, eval⟩ := p.evaluatesFormula below left right
  have measured := bodyMeasure p spec.contextProgram eval
  exact ⟨final, value, eval, decodePaid source canonical p spec caches addition entry eval.1 measured⟩

end Provider

end FirBlueprint.Targets.NatFragment
