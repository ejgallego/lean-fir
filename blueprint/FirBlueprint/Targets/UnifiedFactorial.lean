import FirBlueprint.Targets.CapturedMeasured

/-! Running the recursive factorial in the mixed-ABI showcase.
The join remains visible in the caller's continuation. Every recursive
call runs with an empty join environment and an extra bind frame. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open LCNF.ImpureType (tobject uint8)
open private validationExternals from Fir.Validation.LCNF
open private FirBlueprint.Targets.CoreFragment.invokeSaturated
  FirBlueprint.Targets.CoreFragment.bindParams_arity from FirBlueprint.Targets.CoreFragmentExecution
open private codeOf evalOne evalTwo from FirBlueprint.Targets.CoreFragmentPreservation
open private declarationRequest natRequest from FirBlueprint.Targets.UnifiedFragmentExecution
open private natExternalCall from FirBlueprint.Targets.UnifiedInterpreterLet
open private factorialStep decideFactorial factorialDecl natImport arg letBind
  from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private comparisonRuntime decisionEnv flag Fresh Retains factorialDerivation retainedArgument
  literalHeap factorialProduct from FirBlueprint.Targets.UnifiedFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.Examples

open Recovery (atControl)
open Captures
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

private abbrev Steps := ExecSteps validationExternals
private abbrev machine (r : RuntimeState) (e : Env) (j : JoinEnv) (f : List Frame)
    (code : LCNF.Code .impure) := atControl showcaseProgram r e j f (.code code)

private theorem natSteps {runtime : RuntimeState} {env callee : Env} {joins : JoinEnv}
    {frames : List Frame} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {target : LCNF.Decl .impure} {op : NatOperation} {args : Array (LCNF.Arg .impure)}
    {lv rv : Value} {left right n : Nat} {metadata : ExternAttrData} {last : MachineState}
    (source : decl.value = .fap target.name args)
    (operands : evalArgs env args = .ok #[lv, rv])
    (found : showcaseProgram.findDecl? target.name = some target)
    (external : target.value = .extern metadata)
    (operation : NatOperation.ofName target.name = some op)
    (bound : bindParams target.params #[lv, rv] = .ok callee)
    (leftArg : NatArgument runtime lv left) (rightArg : NatArgument runtime rv right)
    (next : let response := naturalResponse runtime (NatOperation.evaluate op left right)
            Steps n (machine (semanticExternalRuntimeAfter (natRequest target lv rv) runtime response)
              (bind env decl.fvarId response.value) joins frames tail) last) :
    Steps (n + 3) (machine runtime env joins frames (.let decl tail)) last := by
  let start := machine runtime env joins frames (.let decl tail)
  let staged := { pushBindFrame start decl tail with control := .invokeName target.name #[lv, rv] }
  let waiting := { staged with env := callee, joins := [] }
  let request := natRequest target lv rv
  let response := naturalResponse runtime (NatOperation.evaluate op left right)
  have size := FirBlueprint.Targets.CoreFragment.bindParams_arity bound
  have enter := FirBlueprint.Targets.CoreFragment.invokeSaturated
    (state := staged) rfl found (by simp [size]) bound
  rw [external] at enter
  have classified : coreStep staged = .external request waiting := enter
  have called : validationExternals.call request waiting.runtime = .ok response :=
    natExternalCall operation leftArg rightArg
  have invoked : executeStep validationExternals staged = .next (resumeExternal request waiting response) := by
    simp only [executeStep, classified, called]
  refine .step ?_ (.step invoked (.step rfl next))
  simp [executeStep, coreStep, evalLetValue, source, operands, start, staged, pushBindFrame,
    Bind.bind, Except.bind, pure, Except.pure]

private abbrev joined : JoinEnv := [(decideFactorial.fvarId, decideFactorial)]

private theorem factorialStart {runtime : RuntimeState} {input : Value} {n count : Nat}
    {frames : List Frame} {last : MachineState}
    (inputArg : NatArgument runtime input n)
    (next : Steps count (machine (comparisonRuntime runtime input n)
      (decisionEnv input n) joined frames decideFactorial.value) last) :
    Steps (count + 7) (machine runtime [(⟨`n⟩, input)] [] frames (codeOf factorialDecl)) last := by
  let first := letBind `one tobject (.lit (.nat 1)) <|
    letBind `condition uint8 (.fap ``Nat.decEq #[arg `n, arg `zero]) <|
      .jp decideFactorial (.jmp decideFactorial.fvarId #[arg `condition])
  let check := letBind `condition uint8 (.fap ``Nat.decEq #[arg `n, arg `zero]) <|
    .jp decideFactorial (.jmp decideFactorial.fvarId #[arg `condition])
  let zero := Value.object (.tagged 0)
  let one := Value.object (.tagged 1)
  let bound : Env := [(⟨`zero⟩, zero), (⟨`n⟩, input)]
  refine .step (second := machine runtime bound [] frames first) rfl ?_
  refine .step (second := machine runtime ((⟨`one⟩, one) :: bound) [] frames check) rfl ?_
  refine natSteps (op := .eq) (target := natImport ``Nat.decEq uint8)
    rfl (evalTwo rfl rfl) rfl rfl rfl rfl inputArg (.tagged 0) ?_
  let cont := [(⟨`condition⟩, Value.scalar (.uint8 (flag n))), (⟨`one⟩, one)] ++ bound
  exact .step (second := machine (comparisonRuntime runtime input n) cont joined frames
    (.jmp decideFactorial.fvarId #[arg `condition])) rfl (.step (by cbv) next)

private abbrev yields (runtime : RuntimeState) (env : Env) (frames : List Frame) (v : Value) :=
  atControl showcaseProgram runtime env joined frames (.yielded v)

private theorem factorialCall {runtime middle : RuntimeState} {input result : Value}
    {env lastEnv : Env} {frames : List Frame} {count : Nat}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (source : decl.value = .fap factorialName #[arg `pred])
    (lookupPred : lookup env ⟨`pred⟩ = some input)
    (callee : Steps count
      (machine runtime [(⟨`n⟩, input)] [] [] (codeOf factorialDecl))
      (yields middle lastEnv [] result)) :
    Steps (count + 3) (machine runtime env joined frames (.let decl tail))
      (machine middle (bind env decl.fvarId result) joined frames tail) := by
  let pending := Frame.bind decl.fvarId tail env joined :: frames
  let staged := atControl showcaseProgram runtime env joined pending (.invokeName factorialName #[input])
  have paid := FirTalos.Correctness.ExecSteps.withFrameSuffix (suffix := pending) callee
  have head : executeStep validationExternals (machine runtime env joined frames (.let decl tail)) =
      .next staged := by
    have read : evalArgs env #[arg `pred] = .ok #[input] := evalOne lookupPred
    simp [executeStep, coreStep, evalLetValue, source, read, staged, pending, pushBindFrame,
      Bind.bind, Except.bind, pure, Except.pure]
  exact .step head (.step rfl (execSteps_trans_exact paid (.step rfl (.refl _))))

private theorem factorialSteps (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : Fresh runtime) (inputArg : NatArgument runtime input n) :
    ∃ env, Steps (18 * n + 9) (machine runtime [(⟨`n⟩, input)] [] [] (codeOf factorialDecl))
      (yields (factorialResult n runtime input).1 env [] (factorialResult n runtime input).2) := by
  induction n generalizing runtime input with
  | zero =>
    refine ⟨decisionEnv input 0, factorialStart inputArg ?_⟩
    exact .step (second := machine (comparisonRuntime runtime input 0) (decisionEnv input 0)
      joined [] (.return ⟨`one⟩)) rfl (.step rfl (.refl _))
  | succ n ih =>
    let compared := comparisonRuntime runtime input (n + 1)
    let pred := semanticNaturalExternalResponse compared n
    let beforeCall := semanticExternalRuntimeAfter
      (natRequest (natImport ``Nat.sub tobject) input (.object (.tagged 1))) compared pred
    have hf := literalHeap (runtime := compared) fresh n
    have predArg : NatArgument beforeCall pred.value n :=
      FirBlueprint.Targets.NatFragment.NatArgument.transportHeap
        (FirBlueprint.Targets.NatFragment.literalNatArgument compared n) rfl
    obtain ⟨lastEnv, recursive⟩ := ih (runtime := beforeCall) hf.1 predArg
    obtain ⟨middle, recur, _, recurArg, _, _, keep, _, exactRecur⟩ :=
      factorialDerivation n (runtime := beforeCall) hf.1 predArg
    have left := retainedArgument (before := runtime) (after := middle)
      (fun loc cell old => keep loc cell (hf.2 loc cell old)) inputArg
    rw [exactRecur] at recursive
    change ∃ env, Steps _ _
      (yields (factorialProduct n input (factorialResult n beforeCall pred.value)).1 env []
        (factorialProduct n input (factorialResult n beforeCall pred.value)).2)
    rw [exactRecur]
    let beforeMul : Env := (⟨`recursiveResult⟩, recur) :: (⟨`pred⟩, pred.value) :: decisionEnv input (n + 1)
    let product := factorialProduct n input (middle, recur)
    rw [show 18 * (n + 1) + 9 = (18 * n + 9 + 3 + (1 + 3) + 3 + 1 + 7) by omega]
    refine ⟨(⟨`product⟩, product.2) :: beforeMul, factorialStart inputArg ?_⟩
    refine .step (second := machine compared (decisionEnv input (n + 1)) joined [] factorialStep) rfl ?_
    have old : NatArgument compared input (n + 1) :=
      FirBlueprint.Targets.NatFragment.NatArgument.transportHeap inputArg rfl
    refine natSteps (op := .sub) (target := natImport ``Nat.sub tobject)
      rfl (evalTwo rfl rfl) rfl rfl rfl rfl old (.tagged 1) ?_
    refine execSteps_trans_exact (prefixCount := 18 * n + 9 + 3) (suffixCount := 4)
      (factorialCall rfl rfl recursive) ?_
    refine natSteps (op := .mul) (target := natImport ``Nat.mul tobject)
      rfl (evalTwo rfl rfl) rfl rfl rfl rfl left recurArg ?_
    exact .step rfl (.refl _)

/-- Nine body advances in the base case and eighteen more per successor.
Named invocation and the terminal inspection cost one unit each. -/
theorem factorialRun_iff (n : Nat) {runtime : RuntimeState} {input : Value}
    {fuel : Nat} {obs : Observation}
    (fresh : ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation)
    (inputArg : NatArgument runtime input n) :
    runProgram fuel validationExternals showcaseProgram factorialName #[input] runtime = .done obs ↔
      18 * n + 11 ≤ fuel ∧
        obs = ReturnedObservation (factorialResult n runtime input).1 (factorialResult n runtime input).2 := by
  obtain ⟨env, path⟩ := factorialSteps n fresh inputArg
  have named : Steps (18 * n + 10) (initialState showcaseProgram factorialName #[input] runtime)
      (yields (factorialResult n runtime input).1 env [] (factorialResult n runtime input).2) :=
    .step rfl path
  exact SourceFuel.result_iff named rfl

/-- The recurrence determines the whole runtime and the numerical
answer, including products that require heap naturals. -/
theorem factorialExact (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation)
    (inputArg : NatArgument runtime input n) :
    let result := factorialResult n runtime input
    UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)] (codeOf factorialDecl)
      result.1 (.returned result.2) (factorialAllocationBytes n) ∧
    NatArgument result.1 result.2 n.factorial ∧
    MeasuredReturn showcaseProgram factorialName #[input] runtime result.1 result.2
      (18 * n + 11) (factorialAllocationBytes n) := by
  obtain ⟨final, value, execution, natural, _, _, _, _, exactResult⟩ :=
    factorialDerivation n fresh inputArg
  rw [exactResult]
  refine ⟨execution, natural, ?_⟩
  intro fuel obs cost
  have raw := @factorialRun_iff n runtime input fuel obs fresh inputArg
  rw [exactResult] at raw
  have metered (enough : 18 * n + 11 ≤ fuel) :
      measuredProgram fuel showcaseProgram factorialName #[input] runtime =
        some (.done (ReturnedObservation final value), factorialAllocationBytes n) := by
    refine (unifiedMeasured_atFuel_iff (decl := factorialDecl) (body := codeOf factorialDecl)
      (env := [(⟨`n⟩, input)]) (value := value) factorialAdmitted rfl rfl (by decide) rfl rfl).mpr
      ⟨?_, final, execution, rfl⟩
    exact (factorialRun_iff n fresh inputArg).mpr ⟨enough, by rw [exactResult]⟩
  constructor
  · intro done
    obtain ⟨enough, same⟩ := raw.mp (SourceMeter.run_eq done)
    exact ⟨enough, same, congrArg Prod.snd (Option.some.inj (done.symm.trans (metered enough)))⟩
  · rintro ⟨enough, rfl, rfl⟩
    exact metered enough

set_option maxRecDepth 8192 in
/-- One compilation for every input and store meeting the ABI and
allocation requirements. The same runtime gives the measured source
return and the full target postcondition. -/
theorem factorialMeteredExport :
    ∃ symbolic target hosts, Compiles showcaseProgram symbolic target hosts ∧
      ∀ {runtime initial w n input word},
        ExecutionState unifiedProvider runtime initial w (factorialAllocationBytes n) →
        NatArgument runtime input n →
        ValueRel w .tobject (.word32 word) input →
        let result := factorialResult n runtime input
        NatArgument result.1 result.2 n.factorial ∧
        MeasuredReturn showcaseProgram factorialName #[input] runtime result.1 result.2
          (18 * n + 11) (factorialAllocationBytes n) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule factorialName.toString initial
          [physicalOfLane (.word32 word)] (RefinedReturnPost result.1 result.2 .tobject []) := by
  obtain ⟨sym, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := factorialDecl) (body := codeOf factorialDecl)
      (paramKinds := #[.tobject]) (resultKind := .tobject)
      factorialAdmitted rfl rfl (by decide) (by cbv) (by cbv)
  refine ⟨sym, target, hosts, ⟨lowered, validated, adapted, resolved⟩, ?_⟩
  intro runtime initial w n input word state inputArg repr
  obtain ⟨execution, natural, meter⟩ := factorialExact n state.related.heap.locationsBeforeNext inputArg
  exact ⟨natural, meter, (agree (args := #[input]) (physical := [physicalOfLane (.word32 word)])
    state rfl (.cons (.word32 repr) .nil) execution).2⟩

end FirBlueprint.Targets.UnifiedFragment.Examples
