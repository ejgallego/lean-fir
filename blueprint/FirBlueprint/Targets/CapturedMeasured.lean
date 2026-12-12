import FirBlueprint.Targets.CapturedCharges
import FirBlueprint.Targets.UnifiedMeasuredExecution
import FirBlueprint.Targets.UnifiedArrayExtension

/-! Exact fuel, allocation charge and natural result of three Lean captures.
Each export is compiled before quantifying over the represented inputs. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.CapturedObjectFamilyPrograms
open FirBlueprint.Targets.CapturedRealAlgorithms
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private validationExternals from Fir.Validation.LCNF
open private affineSource spineSource sumSpineSource TemporaryNat.argument
  from FirBlueprint.Targets.CapturedRealAlgorithms
open private ofRCExecution Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.UnifiedFragment.Captures

/-- The measured call reports a result exactly at and above the threshold.
Both the observation and the byte total are fixed for every such fuel. -/
def MeasuredReturn (program : ImpureProgram) (entry : Name) (args : Array Value)
    (runtime final : RuntimeState) (value : Value) (threshold bytes : Nat) : Prop :=
  ∀ {fuel obs cost}, measuredProgram fuel program entry args runtime = some (.done obs, cost) ↔
    threshold ≤ fuel ∧ obs = ReturnedObservation final value ∧ cost = bytes

variable {program : ImpureProgram} {entry : Name} {args : Array Value}
  {runtime final : RuntimeState} {value : Value} {threshold bytes : Nat}

/-- On completion the symbolic charge is both necessary and sufficient
for the independent source safety predicate. -/
theorem MeasuredReturn.reserve_iff {fuel reserve : Nat}
    (result : MeasuredReturn program entry args runtime final value threshold bytes)
    (enough : threshold ≤ fuel) :
    SafeInvocation fuel reserve program entry args runtime ↔ bytes ≤ reserve :=
  SourceMeter.sufficient_iff localCharge?_exact (result.mpr ⟨enough, rfl, rfl⟩)

/-- Transfer a sharp interpreter threshold to the meter. An actual
return at the threshold supplies the capacity bounds for replay. -/
theorem MeasuredReturn.of_run_iff {decl body env}
    (src : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (raw : ∀ {fuel obs}, runProgram fuel validationExternals program entry args runtime = .done obs ↔
      threshold ≤ fuel ∧ obs = ReturnedObservation final value) :
    MeasuredReturn program entry args runtime final value threshold bytes := by
  have done := (raw (fuel := threshold)
    (obs := ReturnedObservation final value)).mpr ⟨Nat.le_refl _, rfl⟩
  obtain ⟨_, _, path, terminal⟩ := execution.entryChargedUnder src found code positive bound
    (.inr (CapacitiesFit.of_return done (result := value) rfl))
  intro fuel obs cost
  constructor
  · intro metered
    have done := SourceMeter.run_eq metered
    obtain ⟨enough, same⟩ := raw.mp done
    have replay := path.finished localCharge?_exact terminal (path.count_lt_of_done done)
    exact ⟨enough, same, congrArg Prod.snd (Option.some.inj (metered.symm.trans replay))⟩
  · rintro ⟨enough, rfl, rfl⟩
    exact path.finished localCharge?_exact terminal
      (path.count_lt_of_done (raw.mpr ⟨enough, rfl⟩))

private theorem counted {decl body env steps}
    (src : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (shape : ∀ {add}, program.findDecl? ``Nat.add = some add →
      add.params.map (·.type) = #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject] ∧
        add.type = LCNF.ImpureType.tobject)
    (proof : CountedRC program runtime env body final value bytes steps) :
    MeasuredReturn program entry args runtime final value (steps + 2) bytes := by
  exact MeasuredReturn.of_run_iff src found code positive bound (ofRCExecution shape proof.execution)
    (fun {_ _} => proof.run_iff found code positive bound)

variable {a b : Nat} {av bv : Value} {xs : List Nat} {input : Value}

/-- The input natural numbers can have arbitrary size. Successful raw
evaluation needs no allocation bound from the target. -/
theorem affineRun_iff (left : NatArgument runtime av a) (right : NatArgument runtime bv b)
    (fresh : ∀ loc cell, findCell? runtime.heap loc = some cell → loc < runtime.nextLocation) :
    ∃ final value, NatArgument final value ((a + b) + (a + 1)) ∧
      ∀ {fuel obs}, runProgram fuel validationExternals capturedAffineNat ``sourceAffineNat
        #[av, bv] runtime = .done obs ↔ 15 ≤ fuel ∧ obs = ReturnedObservation final value := by
  obtain ⟨final, value, natural, proof⟩ := affineSource left right fresh
  exact ⟨final, value, natural, fun {_ _} =>
    proof.run_iff affineDecl.findDecl affineDecl.body (by decide) rfl⟩

/-- No target-store assumptions. The affine body uses 13 advances for
three additions, one literal, two releases and return. -/
theorem affineMeasured (left : NatArgument runtime av a) (right : NatArgument runtime bv b)
    (fresh : ∀ loc cell, findCell? runtime.heap loc = some cell → loc < runtime.nextLocation) :
    ∃ final value, NatArgument final value ((a + b) + (a + 1)) ∧
      MeasuredReturn capturedAffineNat ``sourceAffineNat #[av, bv] runtime final value 15 (affineBytes a b) := by
  obtain ⟨final, value, natural, proof⟩ := affineSource left right fresh
  refine ⟨final, value, natural, counted capturedAffineNat_unifiedProgram affineDecl.findDecl
    affineDecl.body (by decide) rfl ?_ proof⟩
  intro add found
  obtain rfl := Option.some.inj (found.symm.trans affineAddDecl.findDecl)
  exact ⟨by cbv, by cbv⟩

theorem spineMeasured {n} (encoded : LengthSpine runtime input n)
    (fresh : ∀ loc cell, findCell? runtime.heap loc = some cell → loc < runtime.nextLocation) :
    ∃ final value, NatArgument final value n ∧
      MeasuredReturn capturedRecursiveLength ``sourceRecursiveLength #[input] runtime final value
        (11 * n + 5) (spineBytes n) := by
  obtain ⟨final, value, _, _, natural, proof⟩ := spineSource encoded fresh
  refine ⟨final, value, TemporaryNat.argument natural, counted capturedRecursiveLength_unifiedProgram
    recursiveLengthDecl.findDecl recursiveLengthDecl.body (by decide) rfl ?_ proof⟩
  intro add found
  obtain rfl := Option.some.inj (found.symm.trans lengthAddDecl.findDecl)
  exact ⟨by cbv, by cbv⟩

theorem lengthMeasured (encoded : EncodedNatList runtime input xs)
    (fresh : ∀ loc cell, findCell? runtime.heap loc = some cell → loc < runtime.nextLocation) :
    ∃ final value, NatArgument final value xs.length ∧
      MeasuredReturn capturedRecursiveLength ``sourceRecursiveLength #[input] runtime final value
        (11 * xs.length + 5) (lengthBytes xs) := by
  rw [lengthBytes_eq]
  exact spineMeasured encoded.toSpine fresh

theorem sumSpineMeasured (encoded : SumSpine runtime input xs)
    (fresh : ∀ loc cell, findCell? runtime.heap loc = some cell → loc < runtime.nextLocation) :
    ∃ final value, NatArgument final value xs.sum ∧
      MeasuredReturn capturedListSum ``sourceListSum #[input] runtime final value
        (11 * xs.length + 5) (sumBytes xs) := by
  obtain ⟨final, value, _, _, natural, proof⟩ := sumSpineSource encoded fresh
  refine ⟨final, value, TemporaryNat.argument natural, counted capturedListSum_unifiedProgram
    sumDecl.findDecl sumDecl.body (by decide) rfl ?_ proof⟩
  intro add found
  obtain rfl := Option.some.inj (found.symm.trans sumAddDecl.findDecl)
  exact ⟨by cbv, by cbv⟩

theorem sumMeasured (encoded : EncodedNatList runtime input xs)
    (fresh : ∀ loc cell, findCell? runtime.heap loc = some cell → loc < runtime.nextLocation) :
    ∃ final value, NatArgument final value xs.sum ∧
      MeasuredReturn capturedListSum ``sourceListSum #[input] runtime final value
        (11 * xs.length + 5) (sumBytes xs) :=
  sumSpineMeasured encoded.toSumSpine fresh

/-- A fixed export covers every represented input to the entry. The
meter identifies the least fuel and charge. The same final source runtime
witnesses the observation, decoded natural and the export postcondition. -/
def NaturalExport (program : ImpureProgram) (entry : Name) (args : Array Value)
    (runtime : RuntimeState) (initial : Wasm.Store Host) (physical : List Wasm.Value)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (answer fuel bytes : Nat) : Prop :=
  ∃ final value, NatArgument final value answer ∧
    MeasuredReturn program entry args runtime final value fuel bytes ∧
    ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
      (RefinedReturnPost final value .tobject [])

private theorem compileNatural {decl body kinds}
    (src : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (parameters : declarationParameterKinds? program decl = some kinds)
    (result : effectiveDeclarationResultKind? decl = some .tobject) :
    ∃ symbolic target hosts, Compiles program symbolic target hosts ∧
      ∀ {runtime initial w bytes args env final value answer fuel} {physical : List Wasm.Value},
        ExecutionState unifiedProvider runtime initial w bytes →
        bindParams decl.params args = .ok env →
        ConstructorArgumentsRelated w kinds.toList physical.reverse args.toList →
        NatArgument final value answer →
        MeasuredReturn program entry args runtime final value fuel bytes →
        NaturalExport program entry args runtime initial physical target hosts answer fuel bytes := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, preserve⟩ :=
    unifiedMeasuredPreservation src found code positive parameters result
  refine ⟨sym, target, hosts, ⟨lowered, validated, adapted, resolved⟩, ?_⟩
  intro runtime initial w bytes args env final value answer fuel physical state bound operands natural measured
  obtain ⟨after, same, terminates⟩ :=
    preserve (value := value) state bound operands (measured.mpr ⟨Nat.le_refl _, rfl, rfl⟩) rfl
  have heap : after.heap = final.heap := congrArg Observation.heap same.symm
  refine ⟨after, value, NatFragment.NatArgument.transportHeap natural heap, ?_, terminates⟩
  intro fuel obs cost
  rw [← same]
  exact measured

theorem affineExport :
    ∃ symbolic target hosts, Compiles capturedAffineNat symbolic target hosts ∧
      ∀ {a b runtime initial w av bv aw bw},
        ExecutionState unifiedProvider runtime initial w (affineBytes a b) →
        NatArgument runtime av a → NatArgument runtime bv b →
        ValueRel w .tobject (.word32 aw) av → ValueRel w .tobject (.word32 bw) bv →
        NaturalExport capturedAffineNat ``sourceAffineNat #[av, bv] runtime initial
          [physicalOfLane (.word32 bw), physicalOfLane (.word32 aw)]
          target hosts ((a + b) + (a + 1)) 15 (affineBytes a b) := by
  obtain ⟨sym, target, hosts, compiled, preserve⟩ :=
    compileNatural (kinds := #[.tobject, .tobject]) capturedAffineNat_unifiedProgram
      affineDecl.findDecl affineDecl.body (by decide) (by cbv) (by cbv)
  refine ⟨sym, target, hosts, compiled, ?_⟩
  intro a b runtime initial w av bv aw bw state left right leftWord rightWord
  obtain ⟨_, _, natural, measured⟩ :=
    affineMeasured left right state.related.heap.locationsBeforeNext
  exact preserve state rfl (.cons (.word32 leftWord) (.cons (.word32 rightWord) .nil)) natural measured

/-- No additional address space is required for the length export.
The values stored in the list can include heap naturals. -/
theorem lengthExport :
    ∃ symbolic target hosts, Compiles capturedRecursiveLength symbolic target hosts ∧
      ∀ {xs runtime initial w input word},
        ExecutionState unifiedProvider runtime initial w 0 →
        EncodedNatList runtime input xs → ValueRel w .tobject (.word32 word) input →
        NaturalExport capturedRecursiveLength ``sourceRecursiveLength #[input] runtime initial
          [physicalOfLane (.word32 word)] target hosts xs.length (11 * xs.length + 5) 0 := by
  obtain ⟨sym, target, hosts, compiled, preserve⟩ :=
    compileNatural (kinds := #[.tobject]) capturedRecursiveLength_unifiedProgram
      recursiveLengthDecl.findDecl recursiveLengthDecl.body (by decide) (by cbv) (by cbv)
  refine ⟨sym, target, hosts, compiled, ?_⟩
  intro xs runtime initial w input word state encoded operand
  have free := encoded.lengthBytes_zero state.related.heap state.budget.endWithinAddressSpace
  obtain ⟨_, _, natural, measured⟩ := lengthMeasured encoded state.related.heap.locationsBeforeNext
  rw [free] at measured
  exact preserve state rfl (.cons (.word32 operand) .nil) natural measured

theorem sumExport :
    ∃ symbolic target hosts, Compiles capturedListSum symbolic target hosts ∧
      ∀ {xs runtime initial w input word},
        ExecutionState unifiedProvider runtime initial w (sumBytes xs) →
        EncodedNatList runtime input xs → ValueRel w .tobject (.word32 word) input →
        NaturalExport capturedListSum ``sourceListSum #[input] runtime initial
          [physicalOfLane (.word32 word)] target hosts xs.sum (11 * xs.length + 5) (sumBytes xs) := by
  obtain ⟨sym, target, hosts, compiled, preserve⟩ :=
    compileNatural (kinds := #[.tobject]) capturedListSum_unifiedProgram
      sumDecl.findDecl sumDecl.body (by decide) (by cbv) (by cbv)
  refine ⟨sym, target, hosts, compiled, ?_⟩
  intro xs runtime initial w input word state encoded operand
  obtain ⟨_, _, natural, measured⟩ :=
    sumMeasured encoded state.related.heap.locationsBeforeNext
  exact preserve state rfl (.cons (.word32 operand) .nil) natural measured

end FirBlueprint.Targets.UnifiedFragment.Captures
