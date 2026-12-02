import FirBlueprint.Targets.ReuseFragmentTracked
import FirBlueprint.Targets.CoreFragmentExecution

/-! Source execution and exact allocation charges for the tracked reuse fragment. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets (NatArgument)
open private validationExternals from Fir.Validation.LCNF

open private codeState yieldState invokeSaturated sourceLetStep sourceCallSteps sourceAddSteps
  from FirBlueprint.Targets.CoreFragmentExecution

namespace FirBlueprint.Targets.ReuseFragment

variable {program : ImpureProgram}

/--
A successful source path indexed by the bytes charged for its allocations.
A null reuse token charges for a replacement constructor. A retained token
charges zero bytes and must designate a live, unique, ordinary constructor
when used. An increment of an ordinary live cell requires wasm32 headroom.
-/
inductive TrackedReuseExecutionBudget (program : ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      TrackedReuseExecutionBudget program runtime env (.return id) runtime value 0
  | literal (source : decl.value = .lit (.nat n))
      (next : TrackedReuseExecutionBudget program (literal runtime (.nat n)).1
        (bind env decl.fvarId (literal runtime (.nat n)).2) tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result
        (naturalAllocationBytes n + bytes)
  | ctor (source : decl.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value))
      (next : TrackedReuseExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result
        (constructorAllocationBytes info + bytes)
  | proj {id : FVarId} (source : decl.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value)
      (next : TrackedReuseExecutionBudget program runtime (bind env decl.fvarId value)
        tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result bytes
  | reset {id : FVarId} (source : decl.value = .reset count id)
      (found : lookup env id = some object)
      (stepped : reset runtime count object = .ok (middle, token))
      (next : TrackedReuseExecutionBudget program middle (bind env decl.fvarId token)
        tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result bytes
  | reuseFresh {id : FVarId} (source : decl.value = .reuse id info updateHeader args)
      (found : lookup env id = some (.reuseToken none))
      (operands : evalArgs env args = .ok fields)
      (stepped : reuse runtime (.reuseToken none) info updateHeader fields = .ok (middle, value))
      (next : TrackedReuseExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result
        (constructorAllocationBytes info + bytes)
  | reuseRetained {id : FVarId} (source : decl.value = .reuse id info updateHeader args)
      (found : lookup env id = some (.reuseToken (some location)))
      (live : getLiveCell runtime location = .ok cell)
      (unique : cell.rc = 1)
      (ordinary : cell.persistent = false)
      (operands : evalArgs env args = .ok fields)
      (stepped : reuse runtime (.reuseToken (some location)) info updateHeader fields =
        .ok (middle, value))
      (next : TrackedReuseExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result bytes
  | inc {id : FVarId}
      (found : lookup env id = some object)
      (headroom : ∀ location cell, object = .object (.heap location) →
        getLiveCell runtime location = .ok cell → cell.persistent = false →
        cell.rc + amount < UInt32.size)
      (stepped : incValue runtime object amount check = .ok middle)
      (next : TrackedReuseExecutionBudget program middle env tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.inc id amount check false tail)
        final result bytes
  | incPersistent {id : FVarId}
      (next : TrackedReuseExecutionBudget program runtime env tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.inc id amount check true tail)
        final result bytes
  | dec {id : FVarId} (found : lookup env id = some object)
      (stepped : decValue runtime object amount true = .ok middle)
      (next : TrackedReuseExecutionBudget program middle env tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.dec id amount true false none tail)
        final result bytes
  | caseOf (selected : SourceCaseResult runtime env cases arm)
      (next : TrackedReuseExecutionBudget program runtime env arm final value bytes) :
      TrackedReuseExecutionBudget program runtime env (.cases cases) final value bytes
  | call {target : LCNF.Decl .impure} (source : decl.value = .fap name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target)
      (code : target.value = .code body)
      (nonempty : 0 < target.params.size)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : TrackedReuseExecutionBudget program runtime calleeEnv body middle value calleeBytes)
      (next : TrackedReuseExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result (calleeBytes + bytes)
  | add {target : LCNF.Decl .impure} (source : decl.value = .fap ``Nat.add args)
      (operands : evalArgs env args = .ok #[leftValue, rightValue])
      (found : program.findDecl? ``Nat.add = some target)
      (external : target.value = .extern metadata)
      (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
      (leftArg : NatArgument runtime leftValue left)
      (rightArg : NatArgument runtime rightValue right)
      (next : TrackedReuseExecutionBudget program
        (FirBlueprint.Targets.NatFragment.additionRuntime runtime leftValue rightValue (left + right))
        (bind env decl.fvarId (literal runtime (.nat (left + right))).2)
        tail final result bytes) :
      TrackedReuseExecutionBudget program runtime env (.let decl tail) final result
        (naturalAllocationBytes (left + right) + bytes)

private theorem TrackedReuseExecutionBudget.yields {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : TrackedReuseExecutionBudget program runtime env code final value bytes) :
    ∃ steps finalEnv, ExecSteps validationExternals steps (codeState program runtime env code)
      (yieldState program final finalEnv value) := by
  induction execution with
  | ret found =>
    rename_i currentEnv _ _ _
    exact ⟨1, currentEnv, .step
      (by simp [executeStep, coreStep, codeState, yieldState, lookupValue, found]) (.refl _)⟩
  | literal source _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, pure, Except.pure])) continued⟩
  | ctor source operands allocated _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, operands, allocated,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | proj source found projected _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, lookupValue, found, projected,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | reset source found stepped _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, lookupValue, found, stepped,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | reuseFresh source found operands stepped _ ih
  | reuseRetained source found _ _ _ operands stepped _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, lookupValue, found, operands, stepped,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | inc found _ stepped _ ih
  | dec found stepped _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, lookupValue, found, stepped]) continued⟩
  | incPersistent _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step rfl continued⟩
  | caseOf selected _ ih =>
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, lookedUp, tagged, chosen]) continued⟩
  | call source operands found code nonempty bound _ _ callIH nextIH =>
    obtain ⟨_, _, calleeSteps⟩ := callIH
    obtain ⟨_, finalEnv, nextSteps⟩ := nextIH
    obtain ⟨steps, executed⟩ := sourceCallSteps source operands found code nonempty bound calleeSteps nextSteps
    exact ⟨steps, finalEnv, executed⟩
  | add source operands found external bound leftArg rightArg _ ih =>
    obtain ⟨_, finalEnv, continued⟩ := ih
    obtain ⟨steps, executed⟩ := sourceAddSteps source operands found external bound leftArg rightArg continued
    exact ⟨steps, finalEnv, executed⟩

/-- The allocation derivation follows the real interpreter to its complete
successful observation, including the trace of external additions. -/
theorem TrackedReuseExecutionBudget.evaluates {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : TrackedReuseExecutionBudget program runtime env code final value bytes) :
    ExecEvaluates validationExternals (codeState program runtime env code)
      (ReturnedObservation final value) := by
  obtain ⟨steps, finalEnv, stepped⟩ := execution.yields
  exact ⟨steps, yieldState program final finalEnv value, stepped, rfl⟩

/-- A saturated invocation of a code declaration executes the charged body. -/
theorem TrackedReuseExecutionBudget.entryEvaluates {name : Name} {decl : LCNF.Decl .impure}
    {args : Array Value} {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (found : program.findDecl? name = some decl)
    (body : decl.value = .code code) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (execution : TrackedReuseExecutionBudget program runtime env code final value bytes) :
    ExecEvaluates validationExternals (initialState program name args runtime)
      (ReturnedObservation final value) := by
  apply NatFragment.prependStep _ execution.evaluates
  rw [executeStep, invokeSaturated (state := initialState program name args runtime) rfl found positive bound, body]
  rfl

end FirBlueprint.Targets.ReuseFragment
