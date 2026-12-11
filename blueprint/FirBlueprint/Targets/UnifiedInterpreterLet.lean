import FirBlueprint.Targets.UnifiedFragmentExternalValues
import FirBlueprint.Targets.UnifiedFragmentLowering
import FirBlueprint.Targets.ArithFragmentPreservation
import FirBlueprint.Targets.CoreFragmentExecution

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ArrayFragment (ArrayExternalBudget)
open private validationExternals from Fir.Validation.LCNF
open private FirBlueprint.Targets.CoreFragment.invokeSaturated from
  FirBlueprint.Targets.CoreFragmentExecution
open private declarationRequest from FirBlueprint.Targets.UnifiedFragmentExecution
open private arrayName_notNat from FirBlueprint.Targets.UnifiedFragmentExternalValues

namespace FirBlueprint.Targets.UnifiedFragment

private theorem arrayExternalValueCount {runtime : RuntimeState} {name : Name}
    {values : Array Value} {response : ExternalResponse} {cost : Nat}
    {op : ArrayOperation} (step : ArrayExternalBudget runtime name values response cost)
    (operation : ArrayOperation.ofName name = some op) :
    values.size = (UnifiedExternal.array op).paramTypes.size := by
  cases step <;> cases operation <;> rfl

private theorem externalLetSteps {program : ImpureProgram} {actual : JoinEnv}
    {runtime : RuntimeState} {env : Env} {decl : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)} {values : Array Value}
    {metadata : ExternAttrData} {response : ExternalResponse} {entry : Name} {op : UnifiedExternal}
    (src : UnifiedProgram program entry)
    (source : decl.value = .fap target.name args)
    (operands : evalArgs env args = .ok values)
    (found : program.findDecl? target.name = some target)
    (external : target.value = .extern metadata)
    (named : UnifiedExternal.ofName target.name = some op)
    (arity : values.size = op.paramTypes.size)
    (called : validationExternals.call (declarationRequest target values) runtime = .ok response) :
    ∃ n, ExecSteps validationExternals (n + 1)
      { program, runtime, env, joins := actual, control := .code (.let decl tail) }
      { program, runtime := semanticExternalRuntimeAfter (declarationRequest target values) runtime response,
        env := bind env decl.fvarId response.value, joins := actual, control := .code tail } := by
  have member := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  obtain ⟨_, _, chosen, _, _, _, types, _, _⟩ := unifiedExternalImport src member external
  cases Option.some.inj (chosen.symm.trans named)
  have size : target.params.size = values.size := by
    rw [← Array.size_map, types, arity]
  have positive : 0 < target.params.size := by
    rw [size, arity]
    cases op with
    | nat _ => exact Nat.zero_lt_succ _
    | array op => cases op <;> decide
  have binds : ∃ calleeEnv, bindParams target.params values = .ok calleeEnv := by
    simp [bindParams, size]
  obtain ⟨calleeEnv, bound⟩ := binds
  let start : MachineState :=
    { program, runtime, env, joins := actual, control := .code (.let decl tail) }
  let staged := { pushBindFrame start decl tail with control := .invokeName target.name values }
  let waiting := { staged with env := calleeEnv, joins := [] }
  let request := declarationRequest target values
  let finish : MachineState :=
    { program, runtime := semanticExternalRuntimeAfter request runtime response,
      env := bind env decl.fvarId response.value, joins := actual, control := .code tail }
  have stagedStep : executeStep validationExternals start = .next staged := by
    simp [executeStep, coreStep, evalLetValue, source, operands, start, staged,
      pushBindFrame, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have enter := FirBlueprint.Targets.CoreFragment.invokeSaturated
    (state := staged) rfl found positive bound
  rw [external] at enter
  have classified : coreStep staged = .external request waiting := by
    simpa [request, waiting, declarationRequest, staged, start, pushBindFrame] using enter
  have invoked : executeStep validationExternals staged =
      .next (resumeExternal request waiting response) := by
    have calledWaiting : validationExternals.call request waiting.runtime = .ok response := by
      simpa [request, waiting, staged, start, pushBindFrame] using called
    simp [executeStep, classified, calledWaiting]
  have resumed : executeStep validationExternals (resumeExternal request waiting response) =
      .next finish := by
    simp [executeStep, coreStep, resumeExternal, MachineState.withValue,
      semanticExternalRuntimeAfter, semanticExternalEvent, request, waiting, staged,
      start, pushBindFrame, finish]
  exact ⟨2, .step stagedStep (.step invoked (.step resumed (.refl finish)))⟩

private def arithOperation : NatOperation → FirBlueprint.Contracts.ArithFragment.NatOperation
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .eq => .eq
  | .lt => .lt
  | .le => .le

private theorem arithOfName (name : Name) :
    FirBlueprint.Contracts.ArithFragment.NatOperation.ofName name =
      (NatOperation.ofName name).map arithOperation := by
  unfold FirBlueprint.Contracts.ArithFragment.NatOperation.ofName NatOperation.ofName
  split_ifs <;> rfl

private theorem natOperationName {name : Name} {op : NatOperation}
    (operation : NatOperation.ofName name = some op) :
    name = (arithOperation op).name := by
  have recognized : FirBlueprint.Contracts.ArithFragment.NatOperation.ofName name =
      some (arithOperation op) := by
    rw [arithOfName, operation]
    rfl
  exact (FirBlueprint.Contracts.ArithFragment.NatOperation.name_of_ofName recognized).symm

private theorem natExternalCall {target : LCNF.Decl .impure} {runtime : RuntimeState}
    {leftValue rightValue : Value} {left right : Nat} {op : NatOperation}
    (operation : NatOperation.ofName target.name = some op)
    (leftArg : NatArgument runtime leftValue left) (rightArg : NatArgument runtime rightValue right) :
    validationExternals.call (declarationRequest target #[leftValue, rightValue]) runtime =
      .ok (naturalResponse runtime (NatOperation.evaluate op left right)) := by
  have name : (declarationRequest target #[leftValue, rightValue]).name =
      (arithOperation op).name := by
    simpa [declarationRequest] using natOperationName operation
  have responses : naturalResponse runtime (NatOperation.evaluate op left right) =
      FirBlueprint.Targets.ArithFragment.arithExternalResponse runtime
        (FirBlueprint.Targets.ArithFragment.evalNatOperation (arithOperation op) left right) := by
    cases op <;> rfl
  rw [responses]
  exact FirBlueprint.Targets.ArithFragment.validation_arithNat
    (request := declarationRequest target #[leftValue, rightValue])
    (op := arithOperation op) name rfl leftArg rightArg

/-- Every non-code-call let derivation is one or three actual source-machine steps. -/
theorem UnifiedLetExecution.steps {program entry runtime env decl middle value cost}
    (src : UnifiedProgram program entry)
    (step : UnifiedLetExecution program runtime env decl middle value cost)
    (within : cost < UInt32.size) (actual : JoinEnv) (tail : LCNF.Code .impure) :
    ∃ n, ExecSteps validationExternals (n + 1)
      { program, runtime, env, joins := actual, control := .code (.let decl tail) }
      { program, runtime := middle, env := bind env decl.fvarId value,
        joins := actual, control := .code tail } := by
  cases step with
  | lit source =>
    refine ⟨0, .step ?_ (.refl _)⟩
    simp [executeStep, coreStep, evalLetValue, source, Bind.bind, Except.bind, pure, Except.pure]
  | ctor source operands allocated =>
    refine ⟨0, .step ?_ (.refl _)⟩
    simp [executeStep, coreStep, evalLetValue, source, operands, allocated,
      Bind.bind, Except.bind, pure, Except.pure]
  | proj source found projected =>
    refine ⟨0, .step ?_ (.refl _)⟩
    simp [executeStep, coreStep, evalLetValue, source, lookupValue, found, projected,
      Bind.bind, Except.bind, pure, Except.pure]
  | box source found boxed =>
    refine ⟨0, .step ?_ (.refl _)⟩
    simp [executeStep, coreStep, evalLetValue, source, lookupValue, found, boxed,
      Bind.bind, Except.bind, pure, Except.pure]
  | unbox source found unboxed compatible =>
    refine ⟨0, .step ?_ (.refl _)⟩
    simp [executeStep, coreStep, evalLetValue, source, lookupValue, found, unboxed,
      Bind.bind, Except.bind, pure, Except.pure]
  | natExternal source operands found external operation leftArg rightArg =>
    rename_i args leftValue rightValue metadata op left right target
    have named : UnifiedExternal.ofName target.name = some (.nat op) := by
      simp [UnifiedExternal.ofName, operation, Option.orElse]
    exact externalLetSteps src source operands found external named rfl
      (natExternalCall operation leftArg rightArg)
  | arrayExternal source operands found external operation primitive =>
    rename_i args values metadata arrayOp response target
    have named : UnifiedExternal.ofName target.name = some (.array arrayOp) := by
      rw [UnifiedExternal.ofName, arrayName_notNat operation, operation]
      rfl
    exact externalLetSteps src source operands found external named
      (arrayExternalValueCount primitive operation) (primitive.sourceCall _ _ within)

end FirBlueprint.Targets.UnifiedFragment
