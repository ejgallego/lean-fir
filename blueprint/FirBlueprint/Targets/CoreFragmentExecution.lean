import FirBlueprint.Targets.CoreFragmentLowering
import FirBlueprint.Targets.NatFragmentExecution
import FirTalos.ConcreteArrayExternal

/-! Successful source executions with the cost of their concrete allocations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.CoreFragment

variable {program : Fir.LeanIR.ImpureProgram}

/-- The exact frontier reservation of a successful path through a core body.
The call rule charges the callee and the continuation separately, so the
finite derivation can contain any number of recursive calls. -/
inductive CoreExecutionBudget (program : Fir.LeanIR.ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      CoreExecutionBudget program runtime env (.return id) runtime value 0
  | literal (source : decl.value = .lit (.nat n))
      (next : CoreExecutionBudget program (literal runtime (.nat n)).1
        (bind env decl.fvarId (literal runtime (.nat n)).2) tail final result bytes) :
      CoreExecutionBudget program runtime env (.let decl tail) final result
        (naturalAllocationBytes n + bytes)
  | ctor (source : decl.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value))
      (next : CoreExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      CoreExecutionBudget program runtime env (.let decl tail) final result
        (constructorAllocationBytes info + bytes)
  | proj {id : FVarId} (source : decl.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value)
      (next : CoreExecutionBudget program runtime (bind env decl.fvarId value)
        tail final result bytes) :
      CoreExecutionBudget program runtime env (.let decl tail) final result bytes
  | caseOf (selected : SourceCaseResult runtime env cases arm)
      (next : CoreExecutionBudget program runtime env arm final value bytes) :
      CoreExecutionBudget program runtime env (.cases cases) final value bytes
  | call {target : LCNF.Decl .impure} (source : decl.value = .fap name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target)
      (code : target.value = .code body)
      (nonempty : 0 < target.params.size)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : CoreExecutionBudget program runtime calleeEnv body middle value calleeBytes)
      (next : CoreExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      CoreExecutionBudget program runtime env (.let decl tail) final result (calleeBytes + bytes)
  | add {target : LCNF.Decl .impure} (source : decl.value = .fap ``Nat.add args)
      (operands : evalArgs env args = .ok #[leftValue, rightValue])
      (found : program.findDecl? ``Nat.add = some target)
      (external : target.value = .extern metadata)
      (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
      (leftArg : NatArgument runtime leftValue left)
      (rightArg : NatArgument runtime rightValue right)
      (next : CoreExecutionBudget program
        (NatFragment.additionRuntime runtime leftValue rightValue (left + right))
        (bind env decl.fvarId (literal runtime (.nat (left + right))).2)
        tail final result bytes) :
      CoreExecutionBudget program runtime env (.let decl tail) final result
        (naturalAllocationBytes (left + right) + bytes)

private def codeState (program : Fir.LeanIR.ImpureProgram) (runtime : RuntimeState)
    (env : Env) (code : LCNF.Code .impure) : MachineState :=
  { program, runtime, env, control := .code code }

private def yieldState (program : Fir.LeanIR.ImpureProgram) (runtime : RuntimeState)
    (env : Env) (value : Value) : MachineState :=
  { program, runtime, env, control := .yielded value }

private theorem bindParams_arity {params : Array (LCNF.Param .impure)} {args : Array Value}
    {env : Env} (bound : bindParams params args = .ok env) : params.size = args.size := by
  by_contra mismatch
  simp [bindParams, mismatch] at bound

private theorem invokeSaturated {state : MachineState} {name : Name} {args : Array Value}
    {decl : LCNF.Decl .impure} {env : Env}
    (control : state.control = .invokeName name args)
    (found : state.program.findDecl? name = some decl)
    (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) :
    coreStep state =
      let entered := { state with env, joins := [] }
      match decl.value with
      | .code code => .next { entered with control := .code code }
      | .extern _ => .external
          { name, args, paramTypes := decl.params.map (·.type), resultType := decl.type } entered := by
  have size := bindParams_arity bound
  have argsNonempty : args.isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff]
    intro empty
    simp [empty, size] at positive
  have paramsNonempty : decl.params.isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff]
    intro empty
    simp [empty] at positive
  simp [coreStep, invokeDecl, control, found, argsNonempty, paramsNonempty, size, bound]
  rfl

private theorem sourceLetStep {runtime middle : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {value : Value}
    (evaluated : evalLetValue (codeState program runtime env (.let decl tail)) decl =
      .ok (middle, .value value)) :
    executeStep validationExternals (codeState program runtime env (.let decl tail)) =
      .next (codeState program middle (bind env decl.fvarId value) tail) := by
  unfold codeState at evaluated
  simp [executeStep, coreStep, codeState, evaluated]

private theorem sourceStaged {runtime : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {name : Name}
    {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (source : decl.value = .fap name args) (operands : evalArgs env args = .ok values) :
    executeStep validationExternals (codeState program runtime env (.let decl tail)) =
      .next { pushBindFrame (codeState program runtime env (.let decl tail)) decl tail with
        control := .invokeName name values } := by
  simp [executeStep, coreStep, codeState, evalLetValue, source, operands,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem sourceCallSteps {runtime middle final : RuntimeState}
    {env calleeEnv calleeFinalEnv finalEnv : Env} {decl : LCNF.LetDecl .impure}
    {tail body : LCNF.Code .impure} {name : Name} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)} {values : Array Value} {value result : Value}
    {calleeSteps nextSteps : Nat}
    (source : decl.value = .fap name args) (operands : evalArgs env args = .ok values)
    (found : program.findDecl? name = some target) (code : target.value = .code body)
    (nonempty : 0 < target.params.size) (bound : bindParams target.params values = .ok calleeEnv)
    (callee : ExecSteps validationExternals calleeSteps (codeState program runtime calleeEnv body)
      (yieldState program middle calleeFinalEnv value))
    (next : ExecSteps validationExternals nextSteps
      (codeState program middle (bind env decl.fvarId value) tail)
      (yieldState program final finalEnv result)) :
    ExecSteps validationExternals (calleeSteps + nextSteps + 3) (codeState program runtime env (.let decl tail))
      (yieldState program final finalEnv result) := by
  let staged := { pushBindFrame (codeState program runtime env (.let decl tail)) decl tail with
    control := .invokeName name values }
  let caller : List Frame := [.bind decl.fvarId tail env []]
  have enter := invokeSaturated (state := staged) rfl found nonempty bound
  rw [code] at enter
  have entered : executeStep validationExternals staged =
      .next (withFrameSuffix (codeState program runtime calleeEnv body) caller) := by
    rw [executeStep, enter]
    rfl
  have underCaller := FirTalos.Correctness.ExecSteps.withFrameSuffix (suffix := caller) callee
  exact .step (sourceStaged source operands)
    (.step entered (execSteps_trans_exact (prefixCount := calleeSteps) (suffixCount := nextSteps + 1) underCaller (.step rfl next)))

private theorem sourceAddSteps {runtime final : RuntimeState} {env calleeEnv finalEnv : Env}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)} {leftValue rightValue result : Value}
    {left right steps : Nat} {metadata : Lean.ExternAttrData}
    (source : decl.value = .fap ``Nat.add args)
    (operands : evalArgs env args = .ok #[leftValue, rightValue])
    (found : program.findDecl? ``Nat.add = some target) (external : target.value = .extern metadata)
    (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
    (leftArg : NatArgument runtime leftValue left) (rightArg : NatArgument runtime rightValue right)
    (next : ExecSteps validationExternals steps
      (codeState program (NatFragment.additionRuntime runtime leftValue rightValue (left + right))
        (bind env decl.fvarId (literal runtime (.nat (left + right))).2) tail)
      (yieldState program final finalEnv result)) :
    ExecSteps validationExternals (steps + 3) (codeState program runtime env (.let decl tail))
      (yieldState program final finalEnv result) := by
  let staged := { pushBindFrame (codeState program runtime env (.let decl tail)) decl tail with
    control := .invokeName ``Nat.add #[leftValue, rightValue] }
  let waiting := { staged with env := calleeEnv, joins := [] }
  let request : ExternalRequest := {
    name := ``Nat.add, args := #[leftValue, rightValue],
    paramTypes := target.params.map (·.type), resultType := target.type }
  let response := semanticNaturalExternalResponse runtime (left + right)
  have arity := bindParams_arity bound
  have enter := invokeSaturated (state := staged) rfl found (by simp [arity]) bound
  rw [external] at enter
  have classified : coreStep staged = .external request waiting := enter
  have inputs : NatAddInputs request waiting.runtime left right :=
    ⟨rfl, _, _, rfl, leftArg, rightArg⟩
  have called : validationExternals.call request waiting.runtime = .ok response :=
    (validation_natAdd inputs).1
  have invoked : executeStep validationExternals staged = .next (resumeExternal request waiting response) := by
    simp only [executeStep, classified, called]
  exact .step (sourceStaged source operands) (.step invoked (.step rfl next))

private theorem CoreExecutionBudget.yields {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : CoreExecutionBudget program runtime env code final value bytes) :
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
  | caseOf selected _ ih =>
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, lookedUp, tagged, chosen]) continued⟩
  | call source operands found code nonempty bound _ _ callIH nextIH =>
    obtain ⟨_, _, calleeSteps⟩ := callIH
    obtain ⟨_, finalEnv, nextSteps⟩ := nextIH
    exact ⟨_, finalEnv, sourceCallSteps source operands found code nonempty bound calleeSteps nextSteps⟩
  | add source operands found external bound leftArg rightArg _ ih =>
    obtain ⟨_, finalEnv, continued⟩ := ih
    exact ⟨_, finalEnv, sourceAddSteps source operands found external bound leftArg rightArg continued⟩

/-- The allocation derivation follows the real interpreter to its complete
successful observation, including the trace of external additions. -/
theorem CoreExecutionBudget.evaluates {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : CoreExecutionBudget program runtime env code final value bytes) :
    ExecEvaluates validationExternals (codeState program runtime env code)
      (ReturnedObservation final value) := by
  obtain ⟨steps, finalEnv, stepped⟩ := execution.yields
  exact ⟨steps, yieldState program final finalEnv value, stepped, rfl⟩

/-- A saturated invocation of a code declaration executes the charged body. -/
theorem CoreExecutionBudget.entryTerminal {name : Name} {decl : LCNF.Decl .impure}
    {args : Array Value} {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (found : program.findDecl? name = some decl)
    (body : decl.value = .code code) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (execution : CoreExecutionBudget program runtime env code final value bytes) :
    ∃ n src, ExecSteps validationExternals (n + 1) (initialState program name args runtime) src ∧
      src.runtime = final ∧ src.control = .yielded value ∧ src.frames = [] ∧
      executeStep validationExternals src = .done (ReturnedObservation final value) := by
  obtain ⟨steps, finalEnv, path⟩ := execution.yields
  refine ⟨steps, _, .step ?_ path, rfl, rfl, rfl, rfl⟩
  rw [executeStep, invokeSaturated (state := initialState program name args runtime) rfl found positive bound, body]
  rfl

theorem CoreExecutionBudget.entryEvaluates {name : Name} {decl : LCNF.Decl .impure}
    {args : Array Value} {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (found : program.findDecl? name = some decl)
    (body : decl.value = .code code) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (execution : CoreExecutionBudget program runtime env code final value bytes) :
    ExecEvaluates validationExternals (initialState program name args runtime)
      (ReturnedObservation final value) := by
  obtain ⟨_, _, path, _, _, _, done⟩ := execution.entryTerminal found body positive bound
  exact ⟨_, _, path, done⟩

theorem literalHostStep {initial : Wasm.Store Host} {witness : RefinementWitness}
    {runtime : RuntimeState} {n bytes : Nat}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (budget : initial.host.runtime.heap.AddressSpaceBudget bytes)
    (fits : naturalAllocationBytes n ≤ bytes) :
    ∃ final word nextWitness,
      (naturalLiteralFn n).invoke initial [] =
        .Return [physicalOfLane (.word32 word)] final ∧
      ConcreteRuntimeRel final.host.runtime nextWitness (literal runtime (.nat n)).1 ∧
      PhysicalValueRel nextWitness .tobject (physicalOfLane (.word32 word))
        (literal runtime (.nat n)).2 ∧
      witness.Extends nextWitness ∧
      final.host.externals = initial.host.externals ∧ final.host.failure? = none ∧
      final.host.runtime.heap.AddressSpaceBudget (bytes - naturalAllocationBytes n) := by
  obtain ⟨heap, word, allocated, rest⟩ :=
    related.heap.frontier.allocateNatural_eq_ok_of_budget n budget fits
  obtain ⟨nextWitness, extension, _, invoked, post, result⟩ :=
    naturalLiteralStep_of_refines related allocated
  exact ⟨replaceHeap initial heap, word, nextWitness, invoked, post, result, extension,
    rfl, rfl, rest⟩

private theorem decodeObjectWords (index : Nat) (words : List Word32) :
    decodeConstructorWords index (words.map fun word => physicalOfLane (.word32 word)) =
      .ok words := by
  induction words generalizing index with
  | nil => rfl
  | cons word words ih =>
    simp only [List.map_cons]
    rw [show physicalOfLane (.word32 word) = .i32 (UInt32.ofNat word.value) from rfl,
      decodeConstructorWords, ih, Word32.ofUInt32_ofNat_value]
    rfl

private theorem allocationObjectCountFits {heap : MemoryState} {info : LCNF.CtorInfo}
    {bytes : Nat} (budget : heap.AddressSpaceBudget bytes)
    (fits : constructorAllocationBytes info ≤ bytes) : info.size < UInt32.size := by
  by_cases empty : (info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0
  · simp [empty.1.1]
  · have sizeBound : info.size ≤ (ConstructorLayout.ofInfo info).allocationBytes := by
      have aligned := align8_ge
        (headerBytes + target.semanticSlotBytes * (info.size + info.usize) + info.ssize)
      simp only [ConstructorLayout.ofInfo, target] at aligned ⊢
      omega
    have space := budget.endWithinAddressSpace
    have positive := budget.cursorPositive
    change heap.heapCursor + bytes ≤ 4294967296 at space
    change info.size < 4294967296
    rw [constructorAllocationBytes, ite_eq_right empty] at fits
    omega

/-- Constructor allocation uses the production allocator's exact cost,
including immediate results for nullary constructors. -/
theorem constructorHostStep {initial : Wasm.Store Host} {witness : RefinementWitness}
    {runtime : RuntimeState} {info : LCNF.CtorInfo} {fields : Array Value}
    {words : List Word32} {fieldKinds : Array AbiKind} {bytes : Nat}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (layout : ObjectConstructor info fields.size)
    (lanes : fieldKinds.size = fields.size)
    (operands : List.Forall₂ (fun word value => ValueRel witness .tobject (.word32 word) value)
      words fields.toList)
    (budget : initial.host.runtime.heap.AddressSpaceBudget bytes)
    (fits : constructorAllocationBytes info ≤ bytes) :
    ∃ final word nextWitness middle value,
      allocCtor runtime info fields = .ok (middle, value) ∧
      (allocCtorFn info fieldKinds .tobject).invoke initial
          (words.map fun word => physicalOfLane (.word32 word)) =
        .Return [physicalOfLane (.word32 word)] final ∧
      ConcreteRuntimeRel final.host.runtime nextWitness middle ∧
      PhysicalValueRel nextWitness .tobject (physicalOfLane (.word32 word)) value ∧
      witness.Extends nextWitness ∧
      final.host.externals = initial.host.externals ∧ final.host.failure? = none ∧
      final.host.runtime.heap.AddressSpaceBudget (bytes - constructorAllocationBytes info) := by
  let physical := words.map fun word => physicalOfLane (.word32 word)
  let kinds := Array.replicate fields.size AbiKind.tobject
  have size := operands.length_eq
  simp only [Array.length_toList] at size
  have arity : words.toArray.size = info.size := by simp [size, layout.2.1]
  have tagFits : info.cidx < UInt32.size :=
    Nat.lt_trans layout.1 (by decide)
  have uFits : info.usize < UInt32.size := by rw [layout.2.2.1]; decide
  have sFits : info.ssize < UInt32.size := by rw [layout.2.2.2]; decide
  have objectFits := allocationObjectCountFits budget fits
  obtain ⟨heap, word, allocated, remaining⟩ :=
    related.heap.frontier.allocateConstructor_eq_ok_of_budget info words.toArray arity
      tagFits objectFits uFits sFits budget fits
  have physicalLength : physical.length = kinds.size := by simp [physical, kinds, size]
  have kindCount : kinds.size = info.size := by simp [kinds, layout.2.1]
  have decode := decodeObjectWords 0 words
  have validKinds : kinds.all AbiKind.isObjectField = true := by
    apply Array.all_eq_true'.mpr
    intro kind member
    have same : fields ≠ #[] ∧ kind = .tobject := by simpa [kinds] using member
    rw [same.2]
    rfl
  have invokeEq : (allocCtorFn info fieldKinds .tobject).invoke initial physical =
      allocCtorStep info kinds .tobject initial physical := by
    have same : fieldKinds.size = kinds.size := by simp [kinds, lanes]
    simp only [allocCtorFn, allocCtorStep, same]
  by_cases empty : (info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0
  · obtain ⟨nextWitness, extension, _, invoked, post, result, source⟩ :=
      allocCtorEmptyStep_of_refines (resultKind := .tobject) related physicalLength decode arity layout.2.1.symm
        empty tagFits (by simp [constructorKind, empty, AbiKind.refines]) allocated
    exact ⟨replaceHeap initial heap, word, nextWitness, runtime, _, source,
      invokeEq.trans invoked, post, result, extension, rfl, rfl, remaining⟩
  · have fieldRelated (index : Nat) (kind : AbiKind) (value : Value)
        (available : kinds[index]? = some kind) (found : fields[index]? = some value) :
        ∃ word, words.toArray[index]? = some word ∧ ValueRel witness kind (.word32 word) value := by
      have bounded := (Array.getElem?_eq_some_iff.mp found).choose
      have wordBound : index < words.length := by simpa [size] using bounded
      simp [kinds, bounded] at available
      subst kind
      have valueEq : fields[index] = value := Option.some.inj
        ((Array.getElem?_eq_getElem bounded).symm.trans found)
      subst value
      exact ⟨words[index], by simp [List.getElem?_eq_getElem wordBound],
        operands.get wordBound (by simpa using bounded)⟩
    obtain ⟨extension, invoked, post, result, source⟩ :=
      allocCtorNonemptyStep_of_refines (resultKind := .tobject) related physicalLength decode arity layout.2.1.symm
        kindCount validKinds fieldRelated empty
        tagFits objectFits uFits sFits (by simp [constructorKind, empty, AbiKind.refines]) allocated
    exact ⟨replaceHeap initial heap, word, _, _, _, source, invokeEq.trans invoked, post,
      result, extension, rfl, rfl, remaining⟩

private theorem tobject_of_object {witness : RefinementWitness} {kind : AbiKind}
    {word : Word32} {ref : ObjectRef} (related : ValueRel witness kind (.word32 word) (.object ref)) :
    ValueRel witness .tobject (.word32 word) (.object ref) := by
  cases related with
  | object heap => exact .tobject (.heap heap)
  | tagged tagged => exact .tobject (.tagged tagged)
  | tobject object => exact .tobject object

/-- A successful projection of an object provides its object lane without
requiring the descriptor to use a particular object subkind. -/
theorem objectProjectionHostStep {initial : Wasm.Store Host} {witness : RefinementWitness}
    {runtime : RuntimeState} {word : Word32} {object : Value} {ref : ObjectRef} {index : Nat}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (operand : ValueRel witness .tobject (.word32 word) object)
    (projected : getObjectField runtime object index = .ok (.object ref)) :
    ∃ fieldWord,
      (objectProjFn index).invoke initial [physicalOfLane (.word32 word)] =
        .Return [physicalOfLane (.word32 fieldWord)] (clearFailure initial) ∧
      ValueRel witness .tobject (.word32 fieldWord) (.object ref) := by
  cases operand with
  | tobject value =>
    cases value with
    | tagged tagged =>
      cases tagged <;> simp [getObjectField, getConstructor, Bind.bind, Except.bind] at projected
    | heap heap =>
      cases heap with
      | mapped mapped =>
        obtain ⟨cell, found, cellRel⟩ := related.heap.concreteToSemantic _ _ mapped
        have live : cell.live = true := by
          cases h : cell.live
          · simp [getObjectField, getConstructor, getLiveCell, found, h, Bind.bind, Except.bind] at projected
          · rfl
        have liveRel := cellRel.live_of_eq_true live
        cases liveRel with
        | constructor _ objectEq ctorRel _ _ _ _ _ =>
          have valueAt := (getObjectField_eq_ok_iff_of_cell _ _ _ _ _ _ found live objectEq).mp projected
          have kindFits := (Array.getElem?_eq_some_iff.mp valueAt).choose
          rw [ctorRel.semanticObjectFields, ← ctorRel.fieldKindsSize] at kindFits
          obtain ⟨fieldWord, read, repr⟩ :=
            ctorRel.readObjectField_refines (Array.getElem?_eq_getElem kindFits) valueAt
          exact ⟨fieldWord, by
            simp [objectProjFn, objectProjStep, clearFailure, physicalOfLane,
              Word32.ofUInt32_ofNat_value, read],
            tobject_of_object repr⟩
        | closure closure =>
          cases closure
          simp_all [getObjectField, getConstructor, getLiveCell, Bind.bind, Except.bind]
        | _ =>
          simp_all [getObjectField, getConstructor, getLiveCell, Bind.bind, Except.bind]

end FirBlueprint.Targets.CoreFragment
