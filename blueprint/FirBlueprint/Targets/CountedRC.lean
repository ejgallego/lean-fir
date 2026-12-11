import FirBlueprint.Targets.ObjectFamilyRCFragment
import FirBlueprint.Targets.SourceFuel

/-! Exact interpreter lengths for the RC derivations of captured arithmetic
and recursive functions. The count excludes the named entry and the terminal
inspection. It is independent of the allocation charge. -/

open Lean Lean.Compiler Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CoreFragment FirBlueprint.Targets.ObjectFamilyRCFragment
open private validationExternals from Fir.Validation.LCNF
open private codeState yieldState invokeSaturated sourceLetStep sourceCallSteps sourceAddSteps
  from FirBlueprint.Targets.CoreFragmentExecution

namespace FirBlueprint.Targets.CapturedRealAlgorithms

/-- A proof of the RC budget paired with the actual path of the given length.
There is no second evaluator. -/
structure CountedRC (program : Fir.LeanIR.ImpureProgram) (runtime : RuntimeState) (env : Env)
    (code : LCNF.Code .impure) (final : RuntimeState) (value : Value) (bytes advances : Nat) : Prop where
  execution : RCExecutionBudget program runtime env code final value bytes
  path : ∃ lastEnv, ExecSteps validationExternals advances (codeState program runtime env code)
    (yieldState program final lastEnv value)

namespace CountedRC

variable {program : Fir.LeanIR.ImpureProgram} {runtime middle final : RuntimeState}
  {env calleeEnv : Env} {binder : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure}
  {value result : Value} {bytes ticks : Nat}

theorem ret {id : FVarId} (found : lookup env id = some value) :
    CountedRC program runtime env (.return id) runtime value 0 1 :=
  ⟨.ret found, env, .step
    (by simp [executeStep, coreStep, codeState, yieldState, lookupValue, found]) (.refl _)⟩

theorem literal {n : Nat} (source : binder.value = .lit (.nat n))
    (next : CountedRC program (literal runtime (.nat n)).1
      (bind env binder.fvarId (literal runtime (.nat n)).2) tail final result bytes ticks) :
    CountedRC program runtime env (.let binder tail) final result
      (naturalAllocationBytes n + bytes) (ticks + 1) := by
  obtain ⟨_, continued⟩ := next.path
  exact ⟨.literal source next.execution, _, .step (sourceLetStep (by
    simp [evalLetValue, codeState, source, pure, Except.pure])) continued⟩

theorem proj {id : FVarId} (source : binder.value = .oproj index id)
    (found : lookup env id = some object)
    (projected : getObjectField runtime object index = .ok value)
    (next : CountedRC program runtime (bind env binder.fvarId value)
      tail final result bytes ticks) :
    CountedRC program runtime env (.let binder tail) final result bytes (ticks + 1) := by
  obtain ⟨_, continued⟩ := next.path
  exact ⟨.proj source found projected next.execution, _, .step (sourceLetStep (by
    simp [evalLetValue, codeState, source, lookupValue, found, projected,
      Bind.bind, Except.bind, pure, Except.pure])) continued⟩

theorem caseOf (selected : SourceCaseResult runtime env cases body)
    (next : CountedRC program runtime env body final value bytes ticks) :
    CountedRC program runtime env (.cases cases) final value bytes (ticks + 1) := by
  refine ⟨.caseOf selected next.execution, ?_⟩
  obtain ⟨_, _, lookedUp, tagged, chosen⟩ := selected
  obtain ⟨_, continued⟩ := next.path
  exact ⟨_, .step (by simp [executeStep, coreStep, codeState, lookedUp, tagged, chosen]) continued⟩

theorem dec {id : FVarId} (found : lookup env id = some object)
    (updated : decValue runtime object amount true = .ok middle)
    (next : CountedRC program middle env tail final result bytes ticks) :
    CountedRC program runtime env (.dec id amount true false fields tail) final result bytes (ticks + 1) := by
  obtain ⟨_, continued⟩ := next.path
  exact ⟨.dec found updated next.execution, _,
    .step (by simp [executeStep, coreStep, codeState, lookupValue, found, updated]) continued⟩

theorem call {target : LCNF.Decl .impure} (source : binder.value = .fap name args)
    (operands : evalArgs env args = .ok values)
    (found : program.findDecl? name = some target)
    (code : target.value = .code body)
    (nonempty : 0 < target.params.size)
    (bound : bindParams target.params values = .ok calleeEnv)
    (callee : CountedRC program runtime calleeEnv body middle value calleeBytes calleeTicks)
    (next : CountedRC program middle (bind env binder.fvarId value)
      tail final result bytes ticks) :
    CountedRC program runtime env (.let binder tail) final result
      (calleeBytes + bytes) (calleeTicks + ticks + 3) := by
  obtain ⟨_, calleeSteps⟩ := callee.path
  obtain ⟨_, nextSteps⟩ := next.path
  exact ⟨.call source operands found code nonempty bound callee.execution next.execution, _,
    sourceCallSteps source operands found code nonempty bound calleeSteps nextSteps⟩

theorem add {target : LCNF.Decl .impure} (source : binder.value = .fap ``Nat.add args)
    (operands : evalArgs env args = .ok #[leftValue, rightValue])
    (found : program.findDecl? ``Nat.add = some target) (external : target.value = .extern metadata)
    (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
    (leftArg : NatArgument runtime leftValue left)
    (rightArg : NatArgument runtime rightValue right)
    (next : CountedRC program
      (NatFragment.additionRuntime runtime leftValue rightValue (left + right))
      (bind env binder.fvarId (Fir.LeanIR.Impure.literal runtime (.nat (left + right))).2)
      tail final result bytes ticks) :
    CountedRC program runtime env (.let binder tail) final result
      (naturalAllocationBytes (left + right) + bytes) (ticks + 3) := by
  obtain ⟨_, continued⟩ := next.path
  exact ⟨.add source operands found external bound leftArg rightArg next.execution, _,
    sourceAddSteps source operands found external bound leftArg rightArg continued⟩

theorem entrySteps {entry args} {decl : LCNF.Decl .impure}
    (proof : CountedRC program runtime env body final value bytes ticks)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env) :
    ∃ last, ExecSteps validationExternals (ticks + 1) (initialState program entry args runtime) last ∧
      executeStep validationExternals last = .done (ReturnedObservation final value) := by
  obtain ⟨_, ran⟩ := proof.path
  exact ⟨_, .step (by
    rw [executeStep, invokeSaturated (state := initialState program entry args runtime)
      rfl found positive bound, code]
    rfl) ran, rfl⟩

theorem run_iff {entry args fuel obs} {decl : LCNF.Decl .impure}
    (proof : CountedRC program runtime env body final value bytes ticks)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env) :
    runProgram fuel validationExternals program entry args runtime = .done obs ↔
      ticks + 2 ≤ fuel ∧ obs = ReturnedObservation final value := by
  obtain ⟨_, path, terminal⟩ := proof.entrySteps found code positive bound
  exact SourceFuel.result_iff path terminal

end CountedRC

end FirBlueprint.Targets.CapturedRealAlgorithms
