import FirBlueprint.Targets.CoreFragmentExampleLayout
import FirBlueprint.Targets.CoreFragmentExecution

/-! The dynamic limit of Tier 2 admission and the verified example executions. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.CoreFragment

/-- The exact cost of a saturated entry's observed execution. -/
def CoreEntryBudget (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (args : Array Value) (runtime : RuntimeState) (observation : Observation) (bytes : Nat) : Prop :=
  ∃ decl body env final value,
    program.findDecl? entryName = some decl ∧ decl.value = .code body ∧
    0 < decl.params.size ∧ bindParams decl.params args = .ok env ∧
    CoreExecutionBudget program runtime env body final value bytes ∧
    observation = ReturnedObservation final value

theorem CoreEntryBudget.evaluates {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {args : Array Value} {runtime : RuntimeState} {observation : Observation} {bytes : Nat}
    (cost : CoreEntryBudget program entry args runtime observation bytes) :
    ExecEvaluates validationExternals (initialState program entry args runtime) observation := by
  obtain ⟨_, _, _, _, _, found, code, positive, bound, ran, rfl⟩ := cost
  exact ran.entryEvaluates found code positive bound

/-- Successful-entry refinement with the original concrete return
postcondition and the frontier cost of the observed source execution. -/
def PreservesCoreExecution (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) : Prop :=
  ∀ (runtime : RuntimeState) (initial : Wasm.Store Host) (witness : RefinementWitness)
    (args : Array Value) (argWords : List Word32) (bytes : Nat)
    (observation : Observation) (value : Value),
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    initial.host.externals = natAddProvider →
    List.Forall₂ (fun word arg => ValueRel witness .tobject (.word32 word) arg)
      argWords args.toList →
    initial.host.runtime.heap.AddressSpaceBudget bytes →
    CoreEntryBudget program entryName args runtime observation bytes →
    ExecEvaluates validationExternals (initialState program entryName args runtime) observation →
    observation.outcome = .returned value →
    ∃ final,
      observation = ReturnedObservation final value ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
        (argWords.map (fun word => physicalOfLane (.word32 word))).reverse
        (RefinedReturnPost final value .tobject [])

private def emptyStore : Wasm.Store Host :=
  { ({ funcs := [] } : Wasm.Module).initialStore (α := Host) with
    host := { externals := natAddProvider } }

namespace Counterexample

private def entry : Name := `projectErased

private def body : LCNF.Code .impure :=
  .let { fvarId := ⟨`field⟩, binderName := `field, type := LCNF.ImpureType.tobject,
         value := .oproj 0 ⟨`input⟩ } (.return ⟨`field⟩)

private def decl : LCNF.Decl .impure :=
  { name := entry
    params := #[{ fvarId := ⟨`input⟩, binderName := `input, type := LCNF.ImpureType.tobject, borrow := true }]
    type := LCNF.ImpureType.tobject
    value := .code body
    levelParams := []
    recursive := false
    inlineAttr? := none }

private def program : Fir.LeanIR.ImpureProgram := ⟨#[decl]⟩

private def boxInfo : LCNF.CtorInfo :=
  { name := `ErasedField.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }

private def sourceRuntime : RuntimeState := semanticConstructorResult {} boxInfo #[.erased]

private def sourceArg : Value := .object (.heap 0)

private abbrev initial := emptyStore

private theorem relatedInput :
    ∃ (store : Wasm.Store Host) (witness : RefinementWitness) (word : Word32),
      ConcreteRuntimeRel store.host.runtime witness sourceRuntime ∧
      store.host.externals = natAddProvider ∧ store.host.failure? = none ∧
      ValueRel witness .tobject (.word32 word) sourceArg ∧
      store.host.runtime.heap.AddressSpaceBudget 0 := by
  have related : ConcreteRuntimeRel initial.host.runtime (initialWitness #[] #[]) ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial #[] #[] []
  have budget :
      initial.host.runtime.heap.AddressSpaceBudget (ConstructorLayout.ofInfo boxInfo).allocationBytes := by
    constructor <;> decide +kernel
  have fields (index : Nat) (kind : AbiKind) (value : Value)
      (kindAt : (#[.erased] : Array AbiKind)[index]? = some kind)
      (valueAt : (#[.erased] : Array Value)[index]? = some value) :
      ∃ word, (#[Word32.zero] : Array Word32)[index]? = some word ∧
        ValueRel (initialWitness #[] #[]) kind (.word32 word) value := by
    cases index with
    | zero =>
      have kindEq : AbiKind.erased = kind := Option.some.inj kindAt
      have valueEq : Value.erased = value := Option.some.inj valueAt
      cases kindEq
      cases valueEq
      exact ⟨Word32.zero, rfl, .erased⟩
    | succ index => simp at kindAt
  have nonempty : ¬ ((boxInfo.size = 0 ∧ boxInfo.usize = 0) ∧ boxInfo.ssize = 0) := by decide +kernel
  have tagFits : boxInfo.cidx < UInt32.size := by decide +kernel
  have objFits : boxInfo.size < UInt32.size := by decide +kernel
  have usizeFits : boxInfo.usize < UInt32.size := by decide +kernel
  have scalarFits : boxInfo.ssize < UInt32.size := by decide +kernel
  obtain ⟨heap, word, allocated, remaining⟩ :=
    related.heap.frontier.allocateConstructor_nonempty_eq_ok_of_budget boxInfo #[Word32.zero]
      rfl nonempty tagFits objFits usizeFits scalarFits budget (Nat.le_refl _)
  obtain ⟨_, post, result⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.allocateConstructorNonempty
      (fieldKinds := #[.erased]) (semanticFields := #[.erased]) related
      rfl rfl rfl (by decide +kernel) fields nonempty tagFits objFits usizeFits scalarFits allocated
  exact ⟨replaceHeap initial heap, _, word, post, rfl, rfl, result.object_to_tobject,
    by
      change heap.AddressSpaceBudget 0
      simpa only [Nat.sub_self] using remaining⟩

private theorem runSource :
    CoreEntryBudget program entry #[sourceArg] sourceRuntime
      (ReturnedObservation sourceRuntime .erased) 0 ∧
    ExecEvaluates validationExternals (initialState program entry #[sourceArg] sourceRuntime)
      (ReturnedObservation sourceRuntime .erased) := by
  have trace : CoreExecutionBudget program sourceRuntime [(⟨`input⟩, sourceArg)] body
      sourceRuntime .erased 0 := .proj rfl rfl rfl (.ret rfl)
  exact ⟨⟨decl, body, _, sourceRuntime, .erased, rfl, rfl, by decide +kernel, rfl, trace, rfl⟩,
    trace.entryEvaluates rfl rfl (by decide +kernel) rfl⟩

private theorem erasedReturnImpossible {runtime : RuntimeState} {store : Wasm.Store Host}
    {results : List Wasm.Value} :
    ¬ RefinedReturnPost runtime .erased .tobject [] store results := by
  rintro ⟨_, _, _, _, represented, _⟩
  cases represented <;> rename_i impossible <;> cases impossible

/-- A canonical Tier 2 program returns an erased field from a related input
constructor in a clean store. The invocation is saturated and costs zero
bytes. No target can give this observation the required object return ABI. -/
theorem refutesPreservation :
    ∃ program entryName, CoreProgram program entryName ∧ CanonicalCoreProgram program ∧
      ∀ target hosts, ¬ PreservesCoreExecution program entryName target hosts := by
  refine ⟨program, entry, by decide +kernel, by decide +kernel, ?_⟩
  intro target hosts preserves
  obtain ⟨store, witness, word, runtime, installed, _, related, budget⟩ := relatedInput
  obtain ⟨cost, evaluated⟩ := runSource
  obtain ⟨_, _, _, _, fuel, terminates⟩ :=
    preserves sourceRuntime store witness #[sourceArg] [word] 0
      (ReturnedObservation sourceRuntime .erased) .erased runtime installed
      (.cons related .nil) budget cost evaluated rfl
  obtain ⟨_, _, _, result⟩ := terminates fuel (Nat.le_refl _)
  exact erasedReturnImpossible result

end Counterexample

/-- The two static admission checks are insufficient for universal successful
execution preservation at the concrete object ABI. -/
theorem coreFragmentCompilerPreservation_refuted :
    ¬ (∀ {program : Fir.LeanIR.ImpureProgram} {entryName : Name},
      CoreProgram program entryName → CanonicalCoreProgram program →
      ∃ symbolic target hosts,
        lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
        FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
        PreservesCoreExecution program entryName target hosts) := by
  intro preserves
  obtain ⟨_, _, source, canonical, counterexample⟩ := Counterexample.refutesPreservation
  obtain ⟨_, target, hosts, _, _, _, _, execution⟩ := preserves source canonical
  exact counterexample target hosts execution

private theorem wpReturnLocal {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {store : Wasm.Store Host} {locals : Wasm.Locals} {index : Nat} {value : Wasm.Value}
    (loaded : locals.get index = some value) (stack : locals.values = []) :
    Wasm.wp module [.localGet index, .ret] (ExactReturnControlPost store value) store locals env := by
  rw [Wasm.wp_localGet_cons, loaded]
  change Wasm.wp module (.ret :: []) _ store { locals with values := value :: locals.values } env
  rw [Wasm.wp_ret_cons, stack]
  rfl

private theorem wpHostLet {module : Wasm.Module} {hosts : ResolvedHosts}
    {index slot : Nat} {imp : Wasm.ImportDecl}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    {initial final : Wasm.Store Host} {locals updated : Wasm.Locals}
    {reads : List Nat} {args : List Wasm.Value} {result : Wasm.Value}
    {rest : Wasm.Program} {post : Wasm.Assertion Host}
    (imported : module.imports[index]? = some imp)
    (satisfies : hosts.env.Satisfies module hosts.spec)
    (contract : hosts.spec.contracts[index]? = some (fun s a r => r = step s a))
    (parameters : imp.params.length = args.length) (results : imp.results.length = 1)
    (loaded : List.Forall₂ (fun i v => locals.get i = some v) reads args)
    (stack : locals.values = []) (updatedStack : updated.values = [])
    (invoked : step initial args = .Return [result] final)
    (stored : locals.set? slot result = some updated)
    (next : Wasm.wp module rest post final updated hosts.env) :
    Wasm.wp module (reads.map Wasm.Instruction.localGet ++ .call index :: .localSet slot :: rest)
      post initial locals hosts.env := by
  have empty (l : Wasm.Locals) (h : l.values = []) : { l with values := [] } = l := by
    cases l
    cases h
    rfl
  rw [← empty locals stack]
  apply FirTalos.Concrete.wp_localGets [] loaded
  simp only [List.append_nil]
  have size : imp.params.length = args.reverse.length := parameters.trans List.length_reverse.symm
  have arguments : (args.reverse.take imp.params.length).reverse = args := by
    rw [size, List.take_length, List.reverse_reverse]
  apply wp_exact_host_call_of_return imported satisfies
    (List.getElem?_eq_some_iff.mp imported).choose contract arguments invoked
  simp only [results, size, List.drop_length, List.take_succ_cons, List.take_zero, List.append_nil]
  exact FirTalos.Concrete.wp_localSet_of_set stored (empty updated updatedStack ▸ next)

private theorem wpInternalLet {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {index slot : Nat} {initial final : Wasm.Store Host} {locals updated : Wasm.Locals}
    {argument result : Wasm.Value} {argSlot : Nat} {body : Wasm.Program} {post : Wasm.Assertion Host}
    (loaded : locals.get argSlot = some argument)
    (stack : locals.values = []) (updatedStack : updated.values = [])
    (called : Wasm.TerminatesWith env module index initial [argument] (ExactReturnPost final result []))
    (stored : locals.set? slot result = some updated)
    (next : Wasm.wp module body post final updated env) :
    Wasm.wp module (.localGet argSlot :: .call index :: .localSet slot :: body)
      post initial locals env := by
  have empty : { updated with values := [] } = updated := by
    cases updated
    cases updatedStack
    rfl
  rw [Wasm.wp_localGet_cons, loaded, stack]
  exact wp_directCall_let (physicalArgs := [argument]) (tail := []) called stored (empty ▸ next)

private theorem wpTagReturn {module : Wasm.Module} {hosts : ResolvedHosts}
    {imp : Wasm.ImportDecl} {slot index : Nat} {initial final : Wasm.Store Host}
    {locals : Wasm.Locals} {runtime : RuntimeState} {witness : RefinementWitness}
    {arg : Value} {word : Word32} {tag expected : Nat}
    {yes no rest : Wasm.Program} {result : Wasm.Value}
    (imported : module.imports[index]? = some imp)
    (satisfies : hosts.env.Satisfies module hosts.spec)
    (contract : hosts.spec.contracts[index]? = some getTagContract)
    (parameters : imp.params.length = 1) (results : imp.results.length = 1)
    (loaded : locals.get slot = some (physicalOfLane (.word32 word)))
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (operand : ValueRel witness .tobject (.word32 word) arg)
    (tagged : getTag runtime arg = .ok tag) (fits : expected < UInt64.size)
    (selected : Wasm.wp module (if tag = expected then yes else no)
      (ExactReturnControlPost final result) (clearFailure initial) locals hosts.env) :
    Wasm.wp module (.localGet slot :: .call index :: .constI64 (UInt64.ofNat expected) ::
      .eqI64 :: .iff 0 0 yes no :: rest) (ExactReturnControlPost final result) initial locals hosts.env := by
  apply wp_getTag_case_test loaded imported satisfies (List.getElem?_eq_some_iff.mp imported).choose
    contract parameters results related operand tagged fits
  apply Wasm.wp.conseq _ selected
  intro continuation returned
  change continuation = .Return final [result] at returned
  subst continuation
  rfl

private theorem unaryCall {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {fn : Wasm.Function} {index : Nat} {initial final : Wasm.Store Host}
    {argument result : Wasm.Value}
    (defined : module.imports[index]? = none)
    (found : module.funcs[index - module.imports.length]? = some fn)
    (arity : fn.numParams = 1) (results : fn.results.length = 1)
    (body : Wasm.wp module fn.body (ExactReturnControlPost final result)
      initial (fn.toLocals [argument]) env) :
    Wasm.TerminatesWith env module index initial [argument] (ExactReturnPost final result []) := by
  apply terminatesWith_of_wp_body_at defined found
  simpa only [arity, List.take_succ_cons, List.take_zero, List.reverse_singleton] using
    (Wasm.wp.conseq (Q' := FunctionBodyPost fn [argument] (ExactReturnPost final result []))
      (by
        intro continuation returned
        change continuation = .Return final [result] at returned
        subst continuation
        simp [FunctionBodyPost, ExactReturnPost, arity, results]) body)

private theorem exactExport {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {name : String} {index : Nat} {initial final : Wasm.Store Host}
    {argument result : Wasm.Value} {runtime : RuntimeState}
    {value : Value} {witness : RefinementWitness}
    (exported : module.findExport name = some index)
    (called : Wasm.TerminatesWith env module index initial [argument] (ExactReturnPost final result []))
    (related : ConcreteRuntimeRel final.host.runtime witness runtime)
    (represented : PhysicalValueRel witness .tobject result value)
    (clear : final.host.failure? = none) :
    ConcreteExportTerminatesWith env module name initial [argument] (RefinedReturnPost runtime value .tobject []) := by
  obtain ⟨bound, runs⟩ := called
  refine ⟨index, exported, bound, fun fuel enough => ?_⟩
  obtain ⟨values, store, ran, rfl, rfl⟩ := runs fuel enough
  exact ⟨_, _, ran, witness, result, related, clear, represented, rfl⟩

private def compiledSymbolic (program : Fir.LeanIR.ImpureProgram) : Fir.Wasm.Module :=
  (lowerSupported program).toOption.getD (coreSymbolicModule program #[])

private def compiledTarget (program : Fir.LeanIR.ImpureProgram) : FirTalos.AdaptedModule :=
  (FirTalos.adapt (compiledSymbolic program)).toOption.getD
    { wasmModule := { funcs := [] }, sourceMap := { functionOrigins := #[] } }

private def compiledHosts (program : Fir.LeanIR.ImpureProgram) : ResolvedHosts :=
  (resolveHosts (compiledSymbolic program)).toOption.getD { hosts := [] }

private theorem compiled {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    (source : CoreProgram program entry) (canonical : CanonicalCoreProgram program) :
    lowerSupported program = .ok (compiledSymbolic program) ∧
      validateModule (compiledSymbolic program) = .ok () ∧
      FirTalos.adapt (compiledSymbolic program) = .ok (compiledTarget program) ∧
      resolveHosts (compiledSymbolic program) = .ok (compiledHosts program) := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, valid, adapted, resolved⟩ :=
    coreFragmentCompilerAcceptance source canonical
  have symbolicEq : compiledSymbolic program = symbolic := by
    unfold compiledSymbolic
    rw [lowered]
    rfl
  have targetEq : compiledTarget program = target := by
    unfold compiledTarget
    rw [symbolicEq, adapted]
    rfl
  have hostsEq : compiledHosts program = hosts := by
    unfold compiledHosts
    rw [symbolicEq, resolved]
    rfl
  rw [symbolicEq, targetEq, hostsEq]
  exact ⟨lowered, valid, adapted, resolved⟩

private abbrev physical (word : Word32) : Wasm.Value := physicalOfLane (.word32 word)

private theorem relatedWord {witness : RefinementWitness} {word : Word32} {value : Value}
    (represented : PhysicalValueRel witness .tobject (physical word) value) :
    ValueRel witness .tobject (.word32 word) value := by
  obtain ⟨lane, decoded, related⟩ := decodePhysicalLane_of_related represented
  have exactLane : decodePhysicalLane .tobject (physical word) = .ok (.word32 word) := by
    simp [decodePhysicalLane, physicalOfLane, AbiKind.valueType, Word32.ofUInt32_ofNat_value]
  rw [exactLane] at decoded
  cases decoded
  exact related

private theorem resolvedContracts {symbolic : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} (adapted : FirTalos.adapt symbolic = .ok target)
    (resolved : resolveHosts symbolic = .ok hosts) :
    hosts.env.Satisfies target.wasmModule hosts.spec :=
  hosts.satisfies _ ((FirTalos.Correctness.adapt_preserves_import_count adapted).trans
    (resolveHosts_preserves_import_count resolved).symm)

/-- A unary example invocation with its exact source observation and concrete
export postcondition. -/
structure CoreExportRun (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (initial : Wasm.Store Host) (runtime : RuntimeState) (input : Value) (word : Word32)
    (bytes : Nat) (final : RuntimeState) (result : Value) : Prop where
  inputRelated : ∃ witness, ConcreteRuntimeRel initial.host.runtime witness runtime ∧
    ValueRel witness .tobject (.word32 word) input
  installed : initial.host.externals = natAddProvider
  budget : initial.host.runtime.heap.AddressSpaceBudget bytes
  traceCost : CoreEntryBudget program entry #[input] runtime (ReturnedObservation final result) bytes
  source : ExecEvaluates validationExternals (initialState program entry #[input] runtime)
    (ReturnedObservation final result)
  targetReturns : ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial
    [physical word] (RefinedReturnPost final result .tobject [])

namespace Examples

open private ctor from FirBlueprint.Targets.CoreFragmentAcceptance
open private optionWasm pairWasm someWasm noneWasm from FirBlueprint.Targets.CoreFragmentExampleLayout

private abbrev natValue (n : Nat) : Value := .object (.tagged (UInt64.ofNat n))

private abbrev natWord (n : Nat) (fits : n ≤ maxImmediatePayload) : Word32 :=
  Word32.encodeImmediate n fits

private theorem immediateRelated (witness : RefinementWitness) {n : Nat}
    (fits : n ≤ maxImmediatePayload) :
    ValueRel witness .tobject (.word32 (natWord n fits)) (natValue n) := by
  have small : n < UInt64.size := Nat.lt_of_le_of_lt fits (by decide)
  have payload := UInt64.toNat_ofNat_of_lt' small
  simpa only [payload] using
    (ValueRel.tobject (.tagged (TaggedReferenceRel.immediate (UInt64.ofNat n)
      (witness := witness) (by rwa [payload]))))

private def pairInfo : LCNF.CtorInfo := ctor ``Prod.mk 0 2

private def someInfo : LCNF.CtorInfo := ctor ``Option.some 1 1

private abbrev optionTarget := compiledTarget optionPairProgram
private abbrev optionModule := optionExampleModule
private abbrev optionHosts := optionExampleHosts

private theorem optionCompiled :
    lowerSupported optionPairProgram = .ok (compiledSymbolic optionPairProgram) ∧
      validateModule (compiledSymbolic optionPairProgram) = .ok () ∧
      FirTalos.adapt (compiledSymbolic optionPairProgram) = .ok optionTarget ∧
      resolveHosts (compiledSymbolic optionPairProgram) = .ok (compiledHosts optionPairProgram) :=
  compiled (entry := optionPairEntry) (by decide +kernel) (by decide +kernel)

private theorem optionLayout : optionTarget.wasmModule = optionModule ∧
    compiledHosts optionPairProgram = optionHosts :=
  optionExampleLayout optionCompiled.1 optionCompiled.2.2.1 optionCompiled.2.2.2

private theorem optionContracts : optionHosts.env.Satisfies optionModule optionHosts.spec := by
  rw [← optionLayout.1, ← optionLayout.2]
  exact resolvedContracts optionCompiled.2.2.1 optionCompiled.2.2.2

private abbrev pairFunction := pairWasm

private theorem pairHelper {runtime : RuntimeState} {initial : Wasm.Store Host}
    {witness : RefinementWitness} {arg : Value} {word : Word32} {bytes : Nat}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (operand : ValueRel witness .tobject (.word32 word) arg)
    (budget : initial.host.runtime.heap.AddressSpaceBudget bytes)
    (fits : constructorAllocationBytes pairInfo ≤ bytes) :
    ∃ (final : Wasm.Store Host) (result : Word32) (nextWitness : RefinementWitness),
      ConcreteRuntimeRel final.host.runtime nextWitness
        (semanticConstructorResult runtime pairInfo #[arg, natValue 0]) ∧
      PhysicalValueRel nextWitness .tobject (physical result) (.object (.heap runtime.nextLocation)) ∧
      final.host.failure? = none ∧
      Wasm.TerminatesWith optionHosts.env optionModule 5 initial [physical word]
        (ExactReturnPost final (physical result) []) := by
  obtain ⟨afterZero, zero, next, literalCall, zeroRuntime, zeroRelated, extendsZero, _, _, left⟩ :=
    literalHostStep (n := 0) related budget (by simp [naturalAllocationBytes])
  have remaining : afterZero.host.runtime.heap.AddressSpaceBudget bytes := by
    simpa only [show naturalAllocationBytes 0 = 0 from rfl, Nat.sub_zero] using left
  obtain ⟨final, result, nextWitness, middle, value, allocated, ctorCall, post, represented, _, _, clear, _⟩ :=
    constructorHostStep (info := pairInfo) (fields := #[arg, natValue 0])
      (fieldKinds := #[.tobject, .tobject]) zeroRuntime
      (show ObjectConstructor pairInfo 2 by decide +kernel) rfl
      (.cons (operand.witnessExtension extendsZero) (.cons (relatedWord zeroRelated) .nil))
      remaining fits
  have semantic := allocCtor_nonempty_eq runtime pairInfo #[arg, natValue 0] rfl (by decide +kernel)
  change allocCtor runtime pairInfo #[arg, natValue 0] = .ok (middle, value) at allocated
  rw [semantic] at allocated
  cases allocated
  refine ⟨final, result, nextWitness, post, represented, clear, ?_⟩
  apply unaryCall (fn := pairFunction) rfl rfl rfl rfl
  let frame := pairFunction.toLocals [physical word]
  let withZero : Wasm.Locals := { frame with locals := [physical zero, .i32 0] }
  let withPair : Wasm.Locals := { frame with locals := [physical zero, physical result] }
  refine wpHostLet (reads := []) (updated := withZero)
    (step := naturalLiteralStep 0) rfl optionContracts rfl rfl rfl .nil rfl rfl literalCall rfl ?_
  refine wpHostLet (reads := [0, 1]) (updated := withPair)
    (step := allocCtorStep pairInfo #[.tobject, .tobject] .tobject)
    rfl optionContracts rfl rfl rfl (.cons rfl (.cons rfl .nil)) rfl rfl ctorCall rfl ?_
  exact wpReturnLocal (locals := withPair) rfl rfl

private def codeOf (decl : LCNF.Decl .impure) : LCNF.Code .impure :=
  match decl.value with
  | .code body => body
  | .extern _ => .unreach LCNF.ImpureType.tobject

private theorem evalOne {env : Env} {id : FVarId} {value : Value}
    (found : lookup env id = some value) :
    evalArgs env #[.fvar id] = .ok #[value] := by
  simp [evalArgs, Array.mapM_eq_mapM_toList, List.mapM, List.mapM.loop, evalArg, found,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem evalTwo {env : Env} {left right : FVarId} {first second : Value}
    (foundLeft : lookup env left = some first) (foundRight : lookup env right = some second) :
    evalArgs env #[.fvar left, .fvar right] = .ok #[first, second] := by
  simp [evalArgs, Array.mapM_eq_mapM_toList, List.mapM, List.mapM.loop, evalArg, foundLeft, foundRight,
    Bind.bind, Except.bind, pure, Except.pure]

private abbrev someInstructions := someWasm
private abbrev noneInstructions := noneWasm
private abbrev optionFunction := optionWasm

/-- The source heap for the two example inputs. The some case contains
Option.some 7, and the none case uses the immediate constructor tag. -/
def optionInputRuntime (isSome : Bool) : RuntimeState :=
  if isSome then semanticConstructorResult {} someInfo #[natValue 7] else {}

def optionInput (isSome : Bool) : Value :=
  if isSome then .object (.heap 0) else natValue 0

def optionPairResultRuntime (isSome : Bool) : RuntimeState :=
  semanticConstructorResult (optionInputRuntime isSome) pairInfo
    #[natValue (if isSome then 7 else 0), natValue 0]

private theorem pairSource (runtime : RuntimeState) (arg : Value) :
    CoreExecutionBudget optionPairProgram runtime [(⟨`value⟩, arg)]
      (codeOf optionPairProgram.decls[1])
      (semanticConstructorResult runtime pairInfo #[arg, natValue 0])
      (.object (.heap runtime.nextLocation)) (constructorAllocationBytes pairInfo) := by
  refine .literal (n := 0) (bytes := constructorAllocationBytes pairInfo) rfl ?_
  exact .ctor (info := pairInfo) (fields := #[arg, natValue 0]) (bytes := 0)
    rfl (evalTwo rfl rfl)
    (allocCtor_nonempty_eq runtime pairInfo #[arg, natValue 0] rfl (by decide +kernel)) (.ret rfl)

private theorem optionBodyTrace (isSome : Bool) :
    CoreExecutionBudget optionPairProgram (optionInputRuntime isSome)
      [(⟨`input⟩, optionInput isSome)] (codeOf optionPairProgram.decls[0])
      (optionPairResultRuntime isSome) (.object (.heap (optionInputRuntime isSome).nextLocation))
      (constructorAllocationBytes pairInfo) := by
  cases isSome
  · refine .caseOf ⟨natValue 0, 0, rfl, rfl, rfl⟩
      (.literal (n := 0) (bytes := constructorAllocationBytes pairInfo) rfl ?_)
    exact .call (calleeBytes := constructorAllocationBytes pairInfo) (bytes := 0)
      rfl (evalOne rfl) (target := optionPairProgram.decls[1]) rfl rfl (by decide +kernel) rfl
      (pairSource (optionInputRuntime false) (natValue 0)) (.ret rfl)
  · refine .caseOf ⟨optionInput true, 1, rfl, rfl, rfl⟩ (.proj rfl rfl rfl ?_)
    exact .call (calleeBytes := constructorAllocationBytes pairInfo) (bytes := 0)
      rfl (evalOne rfl) (target := optionPairProgram.decls[1]) rfl rfl (by decide +kernel) rfl
      (pairSource (optionInputRuntime true) (natValue 7)) (.ret rfl)

private theorem optionTrace (isSome : Bool) :
    CoreEntryBudget optionPairProgram optionPairEntry #[optionInput isSome] (optionInputRuntime isSome)
      (ReturnedObservation (optionPairResultRuntime isSome)
        (.object (.heap (optionInputRuntime isSome).nextLocation))) (constructorAllocationBytes pairInfo) := by
  let decl := optionPairProgram.decls[0]
  exact ⟨decl, _, _, _, _, rfl, rfl, by decide +kernel, rfl, optionBodyTrace isSome, rfl⟩

private theorem optionExport {initial : Wasm.Store Host} {word result : Word32}
    {after : Wasm.Store Host} {isSome : Bool} {witness nextWitness : RefinementWitness} {tag : Nat}
    (runtime : ConcreteRuntimeRel initial.host.runtime witness (optionInputRuntime isSome))
    (operand : ValueRel witness .tobject (.word32 word) (optionInput isSome))
    (tagged : getTag (optionInputRuntime isSome) (optionInput isSome) = .ok tag)
    (selected : Wasm.wp optionModule (if tag = 1 then someInstructions else noneInstructions)
      (ExactReturnControlPost after (physical result)) (clearFailure initial)
      (optionFunction.toLocals [physical word]) optionHosts.env)
    (post : ConcreteRuntimeRel after.host.runtime nextWitness (optionPairResultRuntime isSome))
    (represented : PhysicalValueRel nextWitness .tobject (physical result)
      (.object (.heap (optionInputRuntime isSome).nextLocation)))
    (clear : after.host.failure? = none) :
    ConcreteExportTerminatesWith optionHosts.env optionModule optionPairEntry.toString initial
      [physical word] (RefinedReturnPost (optionPairResultRuntime isSome)
        (.object (.heap (optionInputRuntime isSome).nextLocation)) .tobject []) := by
  apply exactExport (index := 4) rfl _ post represented clear
  apply unaryCall (fn := optionFunction) rfl rfl rfl rfl
  exact wpTagReturn (expected := 1) rfl optionContracts rfl rfl rfl rfl runtime operand
    tagged (by decide +kernel) selected

private theorem optionSomeExport {initial : Wasm.Store Host} {word : Word32}
    {witness : RefinementWitness}
    (runtime : ConcreteRuntimeRel initial.host.runtime witness (optionInputRuntime true))
    (operand : ValueRel witness .tobject (.word32 word) (optionInput true))
    (budget : initial.host.runtime.heap.AddressSpaceBudget (constructorAllocationBytes pairInfo)) :
    ConcreteExportTerminatesWith optionHosts.env optionModule optionPairEntry.toString initial
      [physical word] (RefinedReturnPost (optionPairResultRuntime true) (.object (.heap 1)) .tobject []) := by
  let entered := clearFailure initial
  let resumed := clearFailure entered
  obtain ⟨field, projected, related⟩ :=
    objectProjectionHostStep (initial := entered) (index := 0) (object := optionInput true) (word := word)
      (ref := .tagged 7) runtime operand rfl
  obtain ⟨after, result, next, post, represented, clear, called⟩ :=
    pairHelper (initial := resumed) runtime related budget (Nat.le_refl _)
  apply optionExport (isSome := true) runtime operand (tag := 1) rfl _ post represented clear
  rw [ite_eq_left rfl]
  let frame := optionFunction.toLocals [physical word]
  let withField : Wasm.Locals := { frame with locals := [physical field, .i32 0, .i32 0, .i32 0] }
  let withPair : Wasm.Locals := { frame with locals := [physical field, physical result, .i32 0, .i32 0] }
  refine wpHostLet (reads := [0]) (updated := withField)
    (step := objectProjStep 0) rfl optionContracts rfl rfl rfl (.cons rfl .nil) rfl rfl projected rfl ?_
  exact wpInternalLet (updated := withPair) rfl rfl rfl called rfl (wpReturnLocal rfl rfl)

private theorem optionNoneExport {initial : Wasm.Store Host} {word : Word32}
    {witness : RefinementWitness}
    (runtime : ConcreteRuntimeRel initial.host.runtime witness (optionInputRuntime false))
    (operand : ValueRel witness .tobject (.word32 word) (optionInput false))
    (budget : initial.host.runtime.heap.AddressSpaceBudget (constructorAllocationBytes pairInfo)) :
    ConcreteExportTerminatesWith optionHosts.env optionModule optionPairEntry.toString initial
      [physical word] (RefinedReturnPost (optionPairResultRuntime false) (.object (.heap 0)) .tobject []) := by
  let entered := clearFailure initial
  obtain ⟨afterZero, zero, next, literalCall, zeroRuntime, zeroRelated, _, _, _, left⟩ :=
    literalHostStep (initial := entered) (n := 0) runtime budget (by decide +kernel)
  have remaining : afterZero.host.runtime.heap.AddressSpaceBudget (constructorAllocationBytes pairInfo) := left
  obtain ⟨after, result, nextWitness, post, represented, clear, called⟩ :=
    pairHelper zeroRuntime (relatedWord zeroRelated) remaining (Nat.le_refl _)
  apply optionExport (isSome := false) runtime operand (tag := 0) rfl _ post represented clear
  rw [ite_eq_right (by decide : (0 : Nat) ≠ 1)]
  let frame := optionFunction.toLocals [physical word]
  let withZero : Wasm.Locals := { frame with locals := [.i32 0, .i32 0, physical zero, .i32 0] }
  let withPair : Wasm.Locals := { frame with locals := [.i32 0, .i32 0, physical zero, physical result] }
  refine wpHostLet (reads := []) (updated := withZero)
    (step := naturalLiteralStep 0) rfl optionContracts rfl rfl rfl .nil rfl rfl literalCall rfl ?_
  exact wpInternalLet (updated := withPair) rfl rfl rfl called rfl (wpReturnLocal rfl rfl)

private theorem optionRun (isSome : Bool) :
    ∃ (initial : Wasm.Store Host) (word : Word32),
      CoreExportRun optionPairProgram optionPairEntry optionTarget optionHosts initial
        (optionInputRuntime isSome) (optionInput isSome) word (constructorAllocationBytes pairInfo)
        (optionPairResultRuntime isSome) (.object (.heap (optionInputRuntime isSome).nextLocation)) := by
  let initial := emptyStore
  let witness := initialWitness #[] #[]
  have runtime : ConcreteRuntimeRel initial.host.runtime witness ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial #[] #[] []
  have trace := optionTrace isSome
  cases isSome
  · let word := natWord 0 (by decide)
    have related : ValueRel witness .tobject (.word32 word) (optionInput false) :=
      immediateRelated witness (by decide)
    have budget : initial.host.runtime.heap.AddressSpaceBudget (constructorAllocationBytes pairInfo) := by
      constructor <;> decide +kernel
    exact ⟨initial, word, ⟨⟨witness, runtime, related⟩, rfl, budget, trace, trace.evaluates,
      by
        rw [optionLayout.1]
        exact optionNoneExport runtime related budget⟩⟩
  · let seven := natWord 7 (by decide)
    have related : ValueRel witness .tobject (.word32 seven) (natValue 7) :=
      immediateRelated witness (by decide)
    have budget : initial.host.runtime.heap.AddressSpaceBudget
        (constructorAllocationBytes someInfo + constructorAllocationBytes pairInfo) := by
      constructor <;> decide +kernel
    obtain ⟨before, word, next, middle, value, allocated, _, post, represented, _, installed, _, remaining⟩ :=
      constructorHostStep (info := someInfo) (fields := #[natValue 7]) (fieldKinds := #[.tobject])
        runtime (by decide +kernel) rfl (.cons related .nil) budget (by decide +kernel)
    have semantic := allocCtor_nonempty_eq ({} : RuntimeState) someInfo #[natValue 7] rfl (by decide +kernel)
    rw [semantic] at allocated
    cases allocated
    have operand := relatedWord represented
    exact ⟨before, word, ⟨⟨next, post, operand⟩, installed, remaining, trace, trace.evaluates,
      by
        rw [optionLayout.1]
        exact optionSomeExport post operand remaining⟩⟩

/-- The adapted option export returns the exact pair on both concrete inputs. -/
theorem optionPairCompilerPreservation :
    ∃ symbolic target hosts,
      lowerSupported optionPairProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ isSome : Bool, ∃ (initial : Wasm.Store Host) (word : Word32),
        CoreExportRun optionPairProgram optionPairEntry target hosts initial
          (optionInputRuntime isSome) (optionInput isSome) word (constructorAllocationBytes pairInfo)
          (optionPairResultRuntime isSome) (.object (.heap (optionInputRuntime isSome).nextLocation)) :=
  ⟨_, _, _, optionCompiled.1, optionCompiled.2.1, optionCompiled.2.2.1,
    optionCompiled.2.2.2.trans (congrArg Except.ok optionLayout.2), optionRun⟩

private def listCell (head : Value) (tail : ObjectRef) : ConstructorObject :=
  { tag := 1, objectFields := #[head, .object tail], usizeFields := #[], scalarFields := [] }

/-- A finite List encoding. The index lists the heap locations of the cons
cells in traversal order. The empty list has its immediate tag. -/
inductive EncodedList (runtime : RuntimeState) : ObjectRef → List Location → Prop where
  | nil : EncodedList runtime (.tagged 0) []
  | cons {location : Location} {cell : HeapCell} {head : Value} {tail : ObjectRef} {spine : List Location}
      (found : findCell? runtime.heap location = some cell) (live : cell.live = true)
      (fields : cell.object = .ctor (listCell head tail))
      (rest : EncodedList runtime tail spine) : EncodedList runtime (.heap location) (location :: spine)

private theorem listTag {runtime : RuntimeState} {location : Location} {cell : HeapCell}
    {head : Value} {tail : ObjectRef} (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true) (fields : cell.object = .ctor (listCell head tail)) :
    getTag runtime (.object (.heap location)) = .ok 1 := by
  simp [getTag, getLiveCell, found, live, fields, listCell, Bind.bind, Except.bind, pure, Except.pure]

private theorem listTail {runtime : RuntimeState} {location : Location} {cell : HeapCell}
    {head : Value} {tail : ObjectRef} (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true) (fields : cell.object = .ctor (listCell head tail)) :
    getObjectField runtime (.object (.heap location)) 1 = .ok (.object tail) := by
  simp [getObjectField, getConstructor, getLiveCell, found, live, fields, listCell,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem EncodedList.spineEq {runtime : RuntimeState} {ref : ObjectRef}
    {left right : List Location} (leftList : EncodedList runtime ref left)
    (rightList : EncodedList runtime ref right) : left = right := by
  induction leftList generalizing right with
  | nil => cases rightList; rfl
  | cons found live fields rest ih =>
    cases rightList with
    | cons found' live' fields' rest' =>
      have tail := Value.object.inj (Except.ok.inj
        ((listTail found live fields).symm.trans (listTail found' live' fields')))
      cases tail
      rw [ih rest']

private theorem EncodedList.suffix {runtime : RuntimeState} {ref : ObjectRef}
    {spine : List Location} {location : Location} (encoded : EncodedList runtime ref spine)
    (member : location ∈ spine) :
    ∃ tail, EncodedList runtime (.heap location) tail ∧ tail.length ≤ spine.length := by
  induction encoded with
  | nil => cases member
  | @cons current cell head tail spine found live fields rest ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨location :: spine, .cons found live fields rest, Nat.le_refl _⟩
    · obtain ⟨suffix, encodedSuffix, size⟩ := ih inTail
      exact ⟨suffix, encodedSuffix, Nat.le_trans size (Nat.le_succ _)⟩

private theorem EncodedList.nodup {runtime : RuntimeState} {ref : ObjectRef} {spine : List Location}
    (encoded : EncodedList runtime ref spine) : spine.Nodup := by
  induction encoded with
  | nil => exact .nil
  | @cons location cell head tail spine found live fields rest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro repeated
    obtain ⟨suffix, encodedSuffix, size⟩ := rest.suffix repeated
    have same := encodedSuffix.spineEq (.cons found live fields rest)
    simp [same] at size

private theorem findCellListed {heap : Heap} {location : Location} {cell : HeapCell}
    (found : findCell? heap location = some cell) : location ∈ heap.map Prod.fst := by
  induction heap with
  | nil => simp [findCell?] at found
  | cons entry rest ih =>
    rcases entry with ⟨key, value⟩
    simp only [findCell?] at found
    split at found
    · rename_i same
      exact List.mem_cons.mpr (.inl (eq_of_beq same).symm)
    · exact List.mem_cons.mpr (.inr (ih found))

private theorem EncodedList.inHeap {runtime : RuntimeState} {ref : ObjectRef} {spine : List Location}
    (encoded : EncodedList runtime ref spine) : spine ⊆ runtime.heap.map Prod.fst := by
  induction encoded with
  | nil => simp
  | cons found _ _ _ ih =>
    intro location member
    rcases List.mem_cons.mp member with rfl | tail
    · exact findCellListed found
    · exact ih tail

private theorem EncodedList.lengthFits {runtime : RuntimeState} {ref : ObjectRef} {spine : List Location}
    {heap : MemoryState} {witness : RefinementWitness} (encoded : EncodedList runtime ref spine)
    (related : LiveHeapRel heap witness runtime) (addressSpace : heap.heapCursor ≤ wordModulus) :
    spine.length ≤ maxImmediatePayload := by
  have size := encoded.nodup.length_le_of_subset encoded.inHeap
  rw [List.length_map] at size
  have occupied := related.releaseFuelBound
  change runtime.heap.length * 32 ≤ heap.heapCursor at occupied
  change heap.heapCursor ≤ 4294967296 at addressSpace
  change spine.length ≤ 2147483647
  omega

open private lengthWasm consWasm nilWasm from FirBlueprint.Targets.CoreFragmentExampleLayout

private abbrev lengthModule := lengthExampleModule
private abbrev lengthHosts := lengthExampleHosts
private abbrev lengthTarget := compiledTarget recursiveLengthProgram

private theorem lengthCompiled :
    lowerSupported recursiveLengthProgram = .ok (compiledSymbolic recursiveLengthProgram) ∧
      validateModule (compiledSymbolic recursiveLengthProgram) = .ok () ∧
      FirTalos.adapt (compiledSymbolic recursiveLengthProgram) = .ok lengthTarget ∧
      resolveHosts (compiledSymbolic recursiveLengthProgram) = .ok (compiledHosts recursiveLengthProgram) :=
  compiled (entry := `listLength) (by decide +kernel) (by decide +kernel)

private theorem lengthLayout : lengthTarget.wasmModule = lengthModule ∧
    compiledHosts recursiveLengthProgram = lengthHosts :=
  lengthExampleLayout lengthCompiled.1 lengthCompiled.2.2.1 lengthCompiled.2.2.2

private theorem lengthContracts : lengthHosts.env.Satisfies lengthModule lengthHosts.spec := by
  rw [← lengthLayout.1, ← lengthLayout.2]
  exact resolvedContracts lengthCompiled.2.2.1 lengthCompiled.2.2.2

private theorem lengthCall {initial final : Wasm.Store Host} {localsResult word : Word32}
    {runtime : RuntimeState} {witness : RefinementWitness} {ref : ObjectRef} {tag : Nat}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (operand : ValueRel witness .tobject (.word32 word) (.object ref))
    (tagged : getTag runtime (.object ref) = .ok tag)
    (selected : Wasm.wp lengthModule (if tag = 1 then consWasm else nilWasm)
      (ExactReturnControlPost final (physical localsResult)) (clearFailure initial)
      (lengthWasm.toLocals [physical word]) lengthHosts.env) :
    Wasm.TerminatesWith lengthHosts.env lengthModule 5 initial [physical word]
      (ExactReturnPost final (physical localsResult) []) := by
  apply unaryCall (fn := lengthWasm) rfl rfl rfl rfl
  exact wpTagReturn (expected := 1) rfl lengthContracts rfl rfl rfl rfl related operand
    tagged (by decide +kernel) selected

private theorem natArgument (runtime : RuntimeState) {n : Nat} (fits : n ≤ maxImmediatePayload) :
    NatArgument runtime (natValue n) n := by
  have finite : n < UInt64.size := Nat.lt_of_le_of_lt fits (by decide)
  simpa only [UInt64.toNat_ofNat_of_lt' finite] using
    (NatArgument.tagged (before := runtime) (UInt64.ofNat n))

private theorem zeroCostLiteral {n : Nat} (fits : n ≤ maxImmediatePayload) :
    naturalAllocationBytes n = 0 := by
  have tagged : n ≤ maxTaggedPayload := Nat.le_trans fits (by decide)
  simp [naturalAllocationBytes, tagged, fits]

private theorem literalImmediate (runtime : RuntimeState) {n : Nat} (fits : n ≤ maxImmediatePayload) :
    literal runtime (.nat n) = (runtime, natValue n) := by
  have tagged : n ≤ maxTaggedPayload := Nat.le_trans fits (by decide)
  simp [literal, tagged]

private theorem lengthBodyRun {runtime : RuntimeState} {ref : ObjectRef} {spine : List Location}
    (encoded : EncodedList runtime ref spine) (fits : spine.length ≤ maxImmediatePayload)
    {initial : Wasm.Store Host} {witness : RefinementWitness} {word : Word32}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (operand : ValueRel witness .tobject (.word32 word) (.object ref))
    (installed : initial.host.externals = natAddProvider)
    (budget : initial.host.runtime.heap.AddressSpaceBudget 0) :
    ∃ (final : RuntimeState) (after : Wasm.Store Host) (result : Word32) (nextWitness : RefinementWitness),
      CoreExecutionBudget recursiveLengthProgram runtime [(⟨`input⟩, .object ref)]
        (codeOf recursiveLengthProgram.decls[0]) final (natValue spine.length) 0 ∧
      ConcreteRuntimeRel after.host.runtime nextWitness final ∧
      PhysicalValueRel nextWitness .tobject (physical result) (natValue spine.length) ∧
      after.host.externals = natAddProvider ∧ after.host.failure? = none ∧
      after.host.runtime.heap.AddressSpaceBudget 0 ∧
      Wasm.TerminatesWith lengthHosts.env lengthModule 5 initial [physical word]
        (ExactReturnPost after (physical result) []) := by
  induction encoded generalizing initial word witness with
  | nil =>
    let entered := clearFailure initial
    obtain ⟨after, result, nextWitness, invoked, post, represented, _, provider, clear, remaining⟩ :=
      literalHostStep (initial := entered) (n := 0) related budget (by decide +kernel)
    have source : CoreExecutionBudget recursiveLengthProgram runtime
        [(⟨`input⟩, natValue 0)] (codeOf recursiveLengthProgram.decls[0]) runtime (natValue 0) 0 :=
      .caseOf ⟨natValue 0, 0, rfl, rfl, rfl⟩ (.literal (n := 0) (bytes := 0) rfl (.ret rfl))
    refine ⟨runtime, after, result, nextWitness, source, post, represented, provider.trans installed, clear, remaining, ?_⟩
    apply lengthCall related operand (tag := 0) rfl
    rw [ite_eq_right (by decide : (0 : Nat) ≠ 1)]
    let frame := lengthWasm.toLocals [physical word]
    let withZero : Wasm.Locals := { frame with locals := [.i32 0, .i32 0, .i32 0, .i32 0, physical result] }
    refine wpHostLet (reads := []) (updated := withZero)
      (step := naturalLiteralStep 0) rfl lengthContracts rfl rfl rfl .nil rfl rfl invoked rfl ?_
    exact wpReturnLocal rfl rfl
  | @cons location cell head tail spine found live fields rest ih =>
    let entered := clearFailure initial
    let resumed := clearFailure entered
    have tagged := listTag found live fields
    have projected := listTail found live fields
    obtain ⟨tailWord, readTail, tailRelated⟩ :=
      objectProjectionHostStep (initial := entered) related operand projected
    have tailFits : spine.length ≤ maxImmediatePayload := Nat.le_trans (Nat.le_succ _) fits
    obtain ⟨middle, returned, tailLengthWord, callWitness, callSource, callRuntime, callValue,
      provider, _, callBudget, called⟩ :=
      ih (initial := resumed) (word := tailWord) tailFits related tailRelated installed budget
    obtain ⟨afterOne, oneWord, oneWitness, literalCall, oneRuntime, oneRelated, oneExtends, oneProvider, _, oneBudget⟩ :=
      literalHostStep (n := 1) callRuntime callBudget (by decide +kernel)
    have resultFits : spine.length + 1 ≤ maxImmediatePayload := fits
    have cost := zeroCostLiteral resultFits
    have left := natArgument middle tailFits
    have right : NatArgument middle (natValue 1) 1 := natArgument middle (by decide)
    obtain ⟨after, result, nextWitness, _, addCall, post, represented, clear, finalProvider, remaining⟩ :=
      NatFragment.additionHostStep oneRuntime (oneProvider.trans provider)
        ((relatedWord callValue).witnessExtension oneExtends) (relatedWord oneRelated) left right
        oneBudget (by rw [cost]; exact Nat.zero_le _)
    have resultValue := congrArg Prod.snd (literalImmediate middle resultFits)
    let final := NatFragment.additionRuntime middle (natValue spine.length) (natValue 1) (spine.length + 1)
    change ConcreteRuntimeRel after.host.runtime nextWitness final at post
    have resultRelated : PhysicalValueRel nextWitness .tobject (physical result) (natValue (spine.length + 1)) := by
      change PhysicalValueRel nextWitness .tobject (physical result) (literal middle (.nat (spine.length + 1))).2 at represented
      rw [resultValue] at represented
      exact represented
    have source : CoreExecutionBudget recursiveLengthProgram runtime
        [(⟨`input⟩, .object (.heap location))] (codeOf recursiveLengthProgram.decls[0])
        final (natValue (spine.length + 1)) 0 := by
      refine .caseOf ⟨.object (.heap location), 1, rfl, tagged, rfl⟩ (.proj rfl rfl projected ?_)
      refine .call (target := recursiveLengthProgram.decls[0]) (calleeBytes := 0) (bytes := 0)
        rfl (evalOne rfl) rfl rfl (by decide +kernel) rfl callSource ?_
      refine .literal (n := 1) (bytes := 0) rfl ?_
      have charged : naturalAllocationBytes (spine.length + 1) + 0 = 0 := by simp [cost]
      refine charged ▸ CoreExecutionBudget.add (target := recursiveLengthProgram.decls[1])
        (left := spine.length) (right := 1) (bytes := 0) rfl (evalTwo rfl rfl) rfl rfl rfl left right ?_
      exact .ret (by
        rw [lookup_bind_self]
        exact congrArg some resultValue)
    refine ⟨final, after, result, nextWitness, source, post, resultRelated,
      finalProvider, clear, ?_, ?_⟩
    · simpa only [Nat.zero_sub] using remaining
    · apply lengthCall related operand (tag := 1) tagged
      rw [ite_eq_left rfl]
      let frame := lengthWasm.toLocals [physical word]
      let withTail : Wasm.Locals := { frame with locals := [physical tailWord, .i32 0, .i32 0, .i32 0, .i32 0] }
      let withLength : Wasm.Locals :=
        { frame with locals := [physical tailWord, physical tailLengthWord, .i32 0, .i32 0, .i32 0] }
      let withOne : Wasm.Locals :=
        { frame with locals := [physical tailWord, physical tailLengthWord, physical oneWord, .i32 0, .i32 0] }
      let withSum : Wasm.Locals :=
        { frame with locals := [physical tailWord, physical tailLengthWord, physical oneWord, physical result, .i32 0] }
      refine wpHostLet (reads := [0]) (updated := withTail)
        (step := objectProjStep 1) rfl lengthContracts rfl rfl rfl (.cons rfl .nil) rfl rfl readTail rfl ?_
      refine wpInternalLet (updated := withLength) rfl rfl rfl called rfl ?_
      refine wpHostLet (reads := []) (updated := withOne)
        (step := naturalLiteralStep 1) rfl lengthContracts rfl rfl rfl .nil rfl rfl literalCall rfl ?_
      refine wpHostLet (reads := [2, 3]) (updated := withSum)
        (step := (externalFn natAddExternalOperation .tobject).invoke)
        rfl lengthContracts rfl rfl rfl (.cons rfl (.cons rfl .nil)) rfl rfl addCall rfl ?_
      exact wpReturnLocal rfl rfl

private theorem lengthRun {runtime : RuntimeState} {ref : ObjectRef} {spine : List Location}
    (encoded : EncodedList runtime ref spine) {initial : Wasm.Store Host}
    {witness : RefinementWitness} {word : Word32}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (operand : ValueRel witness .tobject (.word32 word) (.object ref))
    (installed : initial.host.externals = natAddProvider)
    (addressSpace : initial.host.runtime.heap.heapCursor ≤ wordModulus) :
    ∃ final, CoreExportRun recursiveLengthProgram `listLength lengthTarget lengthHosts
      initial runtime (.object ref) word 0 final (natValue spine.length) := by
  have budget : initial.host.runtime.heap.AddressSpaceBudget 0 :=
    ⟨Nat.lt_of_lt_of_le (by decide : 0 < heapBase) related.heap.frontierBase, by simpa using addressSpace⟩
  obtain ⟨final, after, result, nextWitness, source, post, repr, _, clear, _, called⟩ :=
    lengthBodyRun encoded (encoded.lengthFits related.heap addressSpace) related operand installed budget
  have trace : CoreEntryBudget recursiveLengthProgram `listLength #[.object ref] runtime
      (ReturnedObservation final (natValue spine.length)) 0 :=
    ⟨recursiveLengthProgram.decls[0], codeOf recursiveLengthProgram.decls[0], _, _, _,
      rfl, rfl, by decide +kernel, rfl, source, rfl⟩
  refine ⟨final, ⟨⟨witness, related, operand⟩, installed, budget, trace, trace.evaluates, ?_⟩⟩
  rw [lengthLayout.1]
  apply exactExport (index := 5) _ called post repr clear
  simp [lengthExampleModule, Wasm.Module.findExport]

/-- Every finite encoded list in a related wasm32 heap executes the recursive
export and returns its natural length. All literals and sums fit the immediate
lane, as established from the occupied heap size. -/
theorem recursiveLengthCompilerPreservation :
    ∃ symbolic target hosts,
      lowerSupported recursiveLengthProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ (runtime : RuntimeState) (ref : ObjectRef) (spine : List Location)
        (initial : Wasm.Store Host) (witness : RefinementWitness) (word : Word32),
        EncodedList runtime ref spine →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        ValueRel witness .tobject (.word32 word) (.object ref) →
        initial.host.externals = natAddProvider →
        initial.host.runtime.heap.heapCursor ≤ wordModulus →
        ∃ final, CoreExportRun recursiveLengthProgram `listLength target hosts
          initial runtime (.object ref) word 0 final (natValue spine.length) :=
  ⟨_, _, _, lengthCompiled.1, lengthCompiled.2.1, lengthCompiled.2.2.1,
    lengthCompiled.2.2.2.trans (congrArg Except.ok lengthLayout.2),
    fun _ _ _ _ _ _ encoded => lengthRun encoded⟩

private def consInfo : LCNF.CtorInfo := ctor ``List.cons 1 2

private def singletonRuntime : RuntimeState :=
  semanticConstructorResult {} consInfo #[natValue 5, natValue 0]

/-- Heap containing the two-element input list [7, 5]. -/
def twoElementListRuntime : RuntimeState :=
  semanticConstructorResult singletonRuntime consInfo #[natValue 7, .object (.heap 0)]

/-- Construct both related input cells and run the actual recursive export
with no assumptions about source execution or allocation headroom. -/
theorem recursiveLengthTwoCompilerPreservation :
    ∃ (symbolic : Fir.Wasm.Module) (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
      (initial : Wasm.Store Host) (word : Word32) (final : RuntimeState),
      lowerSupported recursiveLengthProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      CoreExportRun recursiveLengthProgram `listLength target hosts initial
        twoElementListRuntime (.object (.heap 1)) word 0 final (natValue 2) := by
  let witness := initialWitness #[] #[]
  have empty : ConcreteRuntimeRel emptyStore.host.runtime witness ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial #[] #[] []
  have capacity : emptyStore.host.runtime.heap.AddressSpaceBudget (2 * constructorAllocationBytes consInfo) := by
    constructor <;> decide +kernel
  have five := immediateRelated witness (n := 5) (by decide)
  have zero := immediateRelated witness (n := 0) (by decide)
  obtain ⟨first, firstWord, firstWitness, single, firstValue, firstAlloc, _, firstRuntime,
    firstRelated, _, firstProvider, _, firstBudget⟩ :=
    constructorHostStep (info := consInfo) (fields := #[natValue 5, natValue 0])
      (fieldKinds := #[.tobject, .tobject]) empty
      (by decide +kernel) rfl (.cons five (.cons zero .nil)) capacity (by decide +kernel)
  rw [allocCtor_nonempty_eq ({} : RuntimeState) consInfo #[natValue 5, natValue 0]
      rfl (by decide +kernel)] at firstAlloc
  cases firstAlloc
  have seven := immediateRelated firstWitness (n := 7) (by decide)
  obtain ⟨initial, word, nextWitness, two, secondValue, secondAlloc, _, both, related, _,
    secondProvider, _, secondBudget⟩ :=
    constructorHostStep (info := consInfo) (fields := #[natValue 7, .object (.heap 0)])
      (fieldKinds := #[.tobject, .tobject]) firstRuntime (by decide +kernel) rfl
      (.cons seven (.cons (relatedWord firstRelated) .nil)) firstBudget (by decide +kernel)
  change allocCtor singletonRuntime consInfo #[natValue 7, .object (.heap 0)] = .ok (two, secondValue)
    at secondAlloc
  rw [allocCtor_nonempty_eq singletonRuntime consInfo #[natValue 7, .object (.heap 0)]
      rfl (by decide +kernel)] at secondAlloc
  cases secondAlloc
  have encoded : EncodedList twoElementListRuntime (.heap 1) [1, 0] :=
    .cons rfl rfl rfl (.cons rfl rfl rfl .nil)
  have space : initial.host.runtime.heap.heapCursor ≤ wordModulus :=
    Nat.le_trans (Nat.le_add_right ..) secondBudget.endWithinAddressSpace
  obtain ⟨final, ran⟩ := lengthRun encoded both (relatedWord related)
    (secondProvider.trans firstProvider) space
  exact ⟨_, _, _, initial, word, final, lengthCompiled.1, lengthCompiled.2.1, lengthCompiled.2.2.1,
    lengthCompiled.2.2.2.trans (congrArg Except.ok lengthLayout.2), ran⟩

end Examples
end FirBlueprint.Targets.CoreFragment
