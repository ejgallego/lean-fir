import FirBlueprint.Targets.ReuseFragmentTrackedExecution
import FirBlueprint.Targets.CoreFragmentUniversal
import FirTalos.ConcreteObservationSensitivity

/-! Exact source allocation charges and the closure-table boundary for tracked reuse. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.ReuseFragment
open FirBlueprint.Targets.CoreFragment (AllObjectFields)
open private evalOne evalTwo from FirBlueprint.Targets.CoreFragmentPreservation
open private nat ctorCell immediate from FirBlueprint.Targets.ReuseFragmentPreservation
open private someInfo pairInfo declaration parameter bindLet from FirBlueprint.Targets.ReuseFragmentAcceptance
open private trackedOptionBody trackedPairBody optionFinal pairFinal keepPairName
  from FirBlueprint.Targets.ReuseFragmentTracked

namespace FirBlueprint.Targets.ReuseFragment.Examples

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 1000000

/-- Only the initial Option allocation advances the frontier. -/
theorem trackedOptionExactBudget :
    TrackedReuseExecutionBudget trackedOptionProgram {} [(⟨`input⟩, nat 7)]
      trackedOptionBody optionFinal (.object (.heap 0)) (constructorAllocationBytes someInfo) := by
  refine .ctor (bytes := 0) (info := someInfo) (fields := #[nat 7])
    (value := .object (.heap 0)) (middle := semanticConstructorResult {} someInfo #[nat 7])
    rfl (evalOne rfl) rfl ?_
  refine .caseOf ⟨.object (.heap 0), 1, rfl, rfl, rfl⟩ (.proj rfl rfl rfl ?_)
  refine .inc rfl (by intro _ _ impossible; cases impossible) rfl ?_
  refine .reset rfl rfl rfl ?_
  refine .literal (n := 1) (bytes := 0) rfl ?_
  refine .add (target := trackedOptionProgram.decls[1]) (left := 7) (right := 1)
    (bytes := 0) rfl (evalTwo rfl rfl) rfl rfl (by cbv) ?_ ?_ ?_
  · exact .tagged 7
  · exact .tagged 1
  · refine .dec rfl rfl (.reuseRetained rfl rfl rfl rfl rfl (by cbv) rfl (.ret rfl))

/-- The shared path charges a second constructor; the retained path charges
only the initial allocation. -/
theorem trackedPairExactBudget (shared : Bool) :
    TrackedReuseExecutionBudget trackedPairProgram {}
      [(⟨`b⟩, nat 11), (⟨`a⟩, nat 7), (⟨`shared⟩, nat (if shared then 1 else 0))]
      trackedPairBody (pairFinal shared) (.object (.heap (if shared then 1 else 0)))
      (constructorAllocationBytes pairInfo + if shared then constructorAllocationBytes pairInfo else 0) := by
  refine .ctor (info := pairInfo) (fields := #[nat 7, nat 11])
    (value := .object (.heap 0)) (middle := semanticConstructorResult {} pairInfo #[nat 7, nat 11])
    rfl (evalTwo rfl rfl) rfl ?_
  refine .proj (value := nat 7) rfl rfl rfl (.proj (value := nat 11) rfl rfl rfl ?_)
  refine .inc rfl (by intro _ _ impossible; cases impossible) rfl ?_
  refine .inc rfl (by intro _ _ impossible; cases impossible) rfl ?_
  cases shared
  · refine .caseOf ⟨nat 0, 0, rfl, rfl, rfl⟩ ?_
    exact .reset rfl rfl rfl (.reuseRetained rfl rfl rfl rfl rfl (by cbv) rfl (.ret rfl))
  · refine .caseOf ⟨nat 1, 1, rfl, rfl, rfl⟩ ?_
    apply TrackedReuseExecutionBudget.call (target := trackedPairProgram.decls[1])
      (calleeBytes := 0) (bytes := constructorAllocationBytes pairInfo) (name := keepPairName) (args := #[.fvar ⟨`cell⟩])
      (values := #[.object (.heap 0)]) (calleeEnv := [(⟨`pair⟩, .object (.heap 0))])
      (value := .object (.heap 0)) (middle := semanticConstructorResult {} pairInfo #[nat 7, nat 11])
    · rfl
    · exact evalOne rfl
    · cbv
    · rfl
    · decide +kernel
    · cbv
    · exact .ret rfl
    refine .inc rfl ?_ rfl (.reset rfl rfl rfl ?_)
    · intro location cell object found _
      cases object
      have eq : cell = ctorCell pairInfo #[nat 7, nat 11] := (Except.ok.inj found).symm
      subst cell
      decide +kernel
    · refine .reuseFresh (bytes := 0) (info := pairInfo) (value := .object (.heap 1))
        rfl rfl (evalTwo rfl rfl) rfl ?_
      exact .dec rfl rfl (.ret rfl)

end FirBlueprint.Targets.ReuseFragment.Examples

namespace FirBlueprint.Targets.ReuseFragment

open private coreResultKind parameterABI from FirBlueprint.Targets.ReuseFragmentTrackedLowering
open private parameterRows from FirBlueprint.Targets.CoreFragmentLowering
open private emptyStore from FirBlueprint.Targets.CoreFragmentPreservation
open private resolveImports from FirTalos.ConcreteResolver

private def decEntry : Name := `dropClosure

private def decBody : LCNF.Code .impure :=
  .dec ⟨`input⟩ 1 true false none (.return ⟨`result⟩)

private def decDecl := declaration decEntry #[parameter `input, parameter `result] (.code decBody)
private def decProgram : ImpureProgram := ⟨#[decDecl]⟩

private theorem decSource : TrackedReuseProgram decProgram decEntry ∧ CanonicalReuseProgram decProgram := by
  constructor <;> decide +kernel

private def decFunction (kind : AbiKind) : Function :=
  { name := decEntry
    params := #[(⟨`input⟩, .tobject), (⟨`result⟩, .tobject)]
    locals := #[]
    results := #[kind]
    body := [.localGet ⟨`input⟩, .call (.runtime (.dec 1 true none)), .localGet ⟨`result⟩, .ret] }

private def decSymbolic (kind : AbiKind) : Fir.Wasm.Module :=
  FirBlueprint.Targets.CoreFragment.coreSymbolicModule decProgram #[decFunction kind]

private theorem decLowered {kind : AbiKind}
    (selected : effectiveDeclarationResultKind? decDecl = some kind) :
    lowerSupported decProgram = .ok (decSymbolic kind) := by
  have admission := trackedReuseStaticAdmission decSource.1 decSource.2
  let ctx : Context := { program := decProgram, localKinds := [(⟨`input⟩, .tobject), (⟨`result⟩, .tobject)] }
  have compiled : compileCode ctx decBody =
      .ok [.localGet ⟨`input⟩, .call (.runtime (.dec 1 true none)), .localGet ⟨`result⟩, .ret] :=
    compileCode_dec (objectKind := .tobject) rfl (compileCode_return (kind := .tobject) rfl)
  have built : lowerDeclWithClosureCandidates decProgram #[] none decDecl =
      .ok (some (decFunction kind)) := by
    have members : decDecl ∈ decProgram.decls.toList := by simp [decProgram]
    have rows : addDeclarationParams decProgram decDecl =
        .ok [(⟨`result⟩, .tobject), (⟨`input⟩, .tobject)] :=
      (parameterRows (parameterABI decSource.1.source decSource.2 members)).2
    have body : decDecl.value = .code decBody := rfl
    simp only [lowerDeclWithClosureCandidates, body, rows, Bind.bind, Except.bind]
    have localRows : collectLocals [] decBody = .ok [] := by cbv
    have refined : refineNamedCallLocalKinds decProgram [] decBody = .ok [] := by cbv
    simp only [localRows, refined]
    rw [show ([(⟨`result⟩, .tobject), (⟨`input⟩, .tobject)] : LocalKinds).reverse = ctx.localKinds from rfl]
    have emitted : compileCode
        { program := decProgram, localKinds := ctx.localKinds, cachedDeclarations := #[] } decBody =
        .ok [.localGet ⟨`input⟩, .call (.runtime (.dec 1 true none)), .localGet ⟨`result⟩, .ret] := compiled
    simp only [List.reverse_nil, List.append_nil, emitted, selected, pure, Except.pure]
    rfl
  have functions : decProgram.decls.filterMapM
      (lowerDeclWithClosureCandidates decProgram #[] none) = .ok (decSymbolic kind).functions := by
    change [decDecl].toArray.filterMapM (lowerDeclWithClosureCandidates decProgram #[] none) = _
    rw [List.filterMapM_toArray]
    simp [built, List.filterMapM, List.filterMapM.loop, Bind.bind, Except.bind, pure, Except.pure, decSymbolic,
      FirBlueprint.Targets.CoreFragment.coreSymbolicModule]
  simp only [lowerSupported, admission.2.2.2.2, lower, lowerWithClosureTargetFilter,
    admission.2.2.2.1, Option.map, functions, Bind.bind, Except.bind, pure, Except.pure]
  cbv

private def closureName : Name := `inputClosure
private def closureRuntime : RuntimeState := semanticClosureResult {} closureName 1 #[]
private def decInitial (heap : MemoryState) : Wasm.Store Host := replaceHeap emptyStore heap

private theorem decInput :
    ∃ (heap : MemoryState) (word : Word32) (witness : RefinementWitness),
      ConcreteRuntimeRel (decInitial heap).host.runtime witness closureRuntime ∧
      AllObjectFields closureRuntime ∧ (decInitial heap).host.externals = natAddProvider ∧
      (decInitial heap).host.failure? = none ∧ (decInitial heap).host.runtime.heap.AddressSpaceBudget 0 ∧
      List.Forall₂ (fun word value => ValueRel witness .tobject (.word32 word) value)
        [word, immediate 7] [Value.object (.heap 0), nat 7] ∧
      decrementReference heap word 1 true #[] =
        .error (.target (.unknownClosureDescriptorId 0)) := by
  have capacity : MemoryState.initial.AllocationCapacity (align8 (headerBytes + 0)) := by
    constructor <;> decide +kernel
  obtain ⟨heap, word, allocated⟩ := MemoryState.initial.allocateObject_eq_ok_of_capacity
    .closure 0 false 0 1 0 0 (by decide +kernel) capacity
  have targetId : closureTargetId #[closureName] closureName = .ok 0 := by cbv
  have descriptorId : closureDescriptorId #[#[]] #[] = .ok 0 := by cbv
  have closure : allocateClosure MemoryState.initial #[closureName] #[#[]]
      closureName 1 #[] #[] = .ok (heap, word) := by
    have size : (ClosureLayout.ofCaptures #[]).allocationBytes - headerBytes = 0 := rfl
    simp [allocateClosure, targetId, descriptorId, size, liftMemory, allocated,
      LinearMemory.writeClosureCaptures, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨related, _, represented⟩ := allocateClosure_liveHeapRel
    MemoryState.initial heap (initialWitness #[closureName] #[#[]]) {}
    #[closureName] #[#[]] closureName 1 #[] #[] #[] word 0 0
    (LiveHeapRel.initial _ _) rfl rfl (by decide) targetId rfl descriptorId rfl rfl rfl
    (by decide) (by decide) (by intro index kind lane found _; simp at found)
    (by intro index kind lane value found _ _; simp at found) closure
  refine ⟨heap, word, _, ConcreteRuntimeRel.initial related rfl rfl rfl [],
    ?_, rfl, rfl, ?_, .cons represented (.cons ?_ .nil), ?_⟩
  · intro loc cell ctor member tag
    simp [closureRuntime, semanticClosureResult, semanticClosureCell] at member
    obtain ⟨_, rfl⟩ := member
    cases tag
  · have budget : MemoryState.initial.AddressSpaceBudget (align8 (headerBytes + 0)) := by
      constructor <;> decide +kernel
    change heap.AddressSpaceBudget 0
    simpa using budget.allocateObject (by decide +kernel) (Nat.le_refl _) allocated
  · exact .tobject (.tagged (.immediate 7 (by decide)))
  · have header := MemoryState.readLiveHeader_of_allocateObject_eq_ok
      MemoryState.initial heap .closure 0 false 0 1 0 0 word allocated
    have wordClass : word.classify = .heap :=
      ((MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ header).1)
    rw [decrementReference]
    simp [List.replicate_succ, List.foldlM_cons, decrementReferenceOnce,
      decrementReferenceOnceFuel, wordClass, header, Header.forAllocation, Header.isPromotedTag,
      readOwnedReferences, ClosureDescriptorTable.lookup?, liftMemory, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

private def closureFinal : RuntimeState :=
  { heap := [(0, { semanticClosureCell closureName 1 #[] with rc := 0, live := false })]
    nextLocation := 1 }

private theorem decBudget :
    TrackedReuseExecutionBudget decProgram closureRuntime
      [(⟨`result⟩, nat 7), (⟨`input⟩, .object (.heap 0))]
      decBody closureFinal (nat 7) 0 :=
  .dec rfl rfl (.ret rfl)

private def decTarget : FirTalos.AdaptedModule := {
  wasmModule := {
    imports := [{ module := "fir", name := "dec_0", params := [.i32], results := [] }]
    funcs := [{
      params := [.i32, .i32]
      locals := []
      results := [.i32]
      body := [.localGet 0, .call 0, .localGet 1, .ret] }]
    exports := [{ name := decEntry.toString, funcIdx := 1 }] }
  sourceMap := { functionOrigins := #[.import (.runtime (.dec 1 true none)), .definition decEntry] } }

private def decHosts : ResolvedHosts :=
  { hosts := [{ key := .runtime (.dec 1 true none), function := decrementFn 1 true none }] }

private theorem decAdapt {kind : AbiKind} {target : FirTalos.AdaptedModule}
    (object : kind.isObjectLike = true) (adapted : FirTalos.adapt (decSymbolic kind) = .ok target) :
    target = decTarget := by
  have terminal : FirTalos.functionTerminal (decSymbolic kind) (decFunction kind) = [] := by
    have last : (decFunction kind).body.getLast? = some .ret := rfl
    simp [FirTalos.functionTerminal, last]
    split <;> simp
  have numeric : FirTalos.instructions (decSymbolic kind) (decFunction kind) [] (decFunction kind).body =
      .ok [.localGet 0, .call 0, .localGet 1, .ret] := by cbv
  have result : FirTalos.abiKind kind = .i32 := by
    cases kind <;> first | rfl | cases object
  have built : (decSymbolic kind).functions.toList.mapM (FirTalos.function (decSymbolic kind)) =
      .ok decTarget.wasmModule.funcs := by
    have fn : FirTalos.function (decSymbolic kind) (decFunction kind) =
        .ok { params := [.i32, .i32], results := [.i32],
              body := [.localGet 0, .call 0, .localGet 1, .ret] } := by
      unfold FirTalos.function
      rw [numeric]
      simp only [terminal, Bind.bind, Except.bind, pure, Except.pure, List.append_nil]
      simp [decFunction, result]
      rfl
    change [decFunction kind].mapM _ = _
    simp [fn, decTarget, List.mapM, List.mapM.loop, Bind.bind, Except.bind, pure, Except.pure]
  have moduleShape : ({
      funcs := decTarget.wasmModule.funcs
      imports := (decSymbolic kind).imports.toList.map FirTalos.importDecl
      exports := (decSymbolic kind).exports.toList.filterMap fun name =>
        ((decSymbolic kind).functions.findIdx? (·.name == name)).map fun index =>
          { name := name.toString, funcIdx := (decSymbolic kind).imports.size + index }
      memory := (decSymbolic kind).memory.map fun memory =>
        { pagesMin := memory.pagesMin
          pagesMax := memory.pagesMax
          data := (decSymbolic kind).dataSegments.toList.map FirTalos.dataSegment }
      memoryExports := (decSymbolic kind).memory.toList.filterMap fun memory =>
        memory.exportName.map fun name => (name, 0)
      globals := FirTalos.globalDecls (decSymbolic kind) } : Wasm.Module) =
        decTarget.wasmModule := by cbv
  have origins : (decSymbolic kind).imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      (decSymbolic kind).functions.map (FirTalos.FunctionOrigin.definition ·.name) =
        decTarget.sourceMap.functionOrigins := by cbv
  have validated := adapt_source_valid adapted
  simp only [FirTalos.adapt, validated, built, Bind.bind, Except.bind, pure, Except.pure,
    moduleShape, origins, throw, throwThe, MonadExceptOf.throw] at adapted
  change (match decTarget.wasmModule.validate with
    | .ok _ => Except.ok decTarget
    | .error message => Except.error (FirTalos.AdapterError.targetValidation message)) =
      Except.ok target at adapted
  split at adapted
  · exact (Except.ok.inj adapted).symm
  · contradiction

private theorem decResolve {kind : AbiKind} {hosts : ResolvedHosts}
    (valid : validateModule (decSymbolic kind) = .ok ())
    (resolved : resolveHosts (decSymbolic kind) = .ok hosts) :
    hosts = decHosts := by
  have selected : resolveHosts (decSymbolic kind) = .ok decHosts := by
    simp only [resolveHosts, valid, Bind.bind, Except.bind, pure, Except.pure]
    have imports : (decSymbolic kind).imports.toList = [runtimeImport 0 (.dec 1 true none)] := by cbv
    rw [imports]
    have same : ([Wasm.ValueType.i32] != [Wasm.ValueType.i32]) = false := by decide
    have empty : (([] : List Wasm.ValueType) != []) = false := by decide
    simp [resolveImports, runtimeImport, RuntimeOp.abiWellFormed, RuntimeOp.signature, hostFn?,
      decrementFn, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType, decHosts, same, empty,
      Bind.bind, Except.bind, pure, Except.pure]
  exact Except.ok.inj (resolved.symm.trans selected)

private theorem decTraps {heap : MemoryState} {word : Word32}
    (failure : decrementReference heap word 1 true #[] =
      .error (.target (.unknownClosureDescriptorId 0))) :
    ¬ ConcreteExportTerminatesWith decHosts.env decTarget.wasmModule decEntry.toString
      (decInitial heap) [.i32 (UInt32.ofNat (immediate 7).value), .i32 (UInt32.ofNat word.value)]
      (RefinedReturnPost closureFinal (nat 7) .tobject []) := by
  have step :
      decrementStep 1 true none (decInitial heap) [.i32 (UInt32.ofNat word.value)] =
        trap (decInitial heap) (.runtime (ConcreteError.target (.unknownClosureDescriptorId 0)).toTrap) := by
    change (match decrementReference heap (Word32.ofUInt32 (UInt32.ofNat word.value)) 1 true #[] with
        | .ok next => Wasm.HostResult.Return [] (replaceHeap (decInitial heap) next)
        | .error error => trap (decInitial heap) (.runtime error.toTrap)) = _
    rw [Word32.ofUInt32_ofNat_value, failure]
  intro success
  apply success.not_trapsWith (trapped := fun _ _ => True)
  let module := decTarget.wasmModule
  let fn : Wasm.Function := {
    params := [.i32, .i32]
    locals := []
    results := [.i32]
    body := [.localGet 0, .call 0, .localGet 1, .ret] }
  have imported : module.imports[0]? =
      some { module := "fir", name := "dec_0", params := [.i32], results := [] } := rfl
  have contract : decHosts.spec.contracts[0]? =
      some (fun initial args result => result = decrementStep 1 true none initial args) := rfl
  let first : Wasm.Value := .i32 (UInt32.ofNat word.value)
  let second : Wasm.Value := .i32 (UInt32.ofNat (immediate 7).value)
  let locals := fn.toLocals [first, second]
  have prior : locals.get 0 = some first := rfl
  have evaluated : Wasm.wp module fn.body (ConcreteFunctionFaultPost (fun _ _ => True))
      (decInitial heap) locals decHosts.env :=
    wp_effect_localGets_of_trap (tail := []) (indices := [0]) (rest := [.localGet 1, .ret])
      (locals := locals) (.cons prior .nil) imported
      (decHosts.satisfies module rfl) (by decide) contract rfl step trivial
  have exported : module.findExport decEntry.toString = some 1 := by
    simp [module, decTarget, Wasm.Module.findExport]
  refine ⟨1, exported, ?_⟩
  apply concreteTrapsWith_of_wp_body_at (function := fn) rfl rfl
  exact evaluated

/-- The entry contract obtained by adding exact tracked execution to the
object-field core entry frame. The concrete host's closure descriptor table
can vary independently of the heap relation and the allocation budget. -/
def PreservesTrackedReuseExecution (program : ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) : Prop :=
  ∀ {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {args : Array Value} {words : List Word32} {bytes : Nat} {value : Value}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {env : Env},
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    AllObjectFields runtime →
    initial.host.externals = natAddProvider →
    initial.host.failure? = none →
    List.Forall₂ (fun word arg => ValueRel witness .tobject (.word32 word) arg) words args.toList →
    initial.host.runtime.heap.AddressSpaceBudget bytes →
    program.findDecl? entryName = some decl →
    decl.value = .code code →
    bindParams decl.params args = .ok env →
    TrackedReuseExecutionBudget program runtime env code final value bytes →
    ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
      (words.map (fun word => physicalOfLane (.word32 word))).reverse
      (RefinedReturnPost final value .tobject [])

/--
The object-field and exact-budget entry frame alone is insufficient for
tracked reuse preservation. A related incoming closure satisfies both.
Dropping its last reference succeeds in FIR and traps in the production
export if the concrete host omits the witness's capture descriptor.
-/
theorem trackedReuseUniversalPreservation_refuted :
    ¬ (∀ {program : ImpureProgram} {entryName : Name},
      TrackedReuseProgram program entryName → CanonicalReuseProgram program →
      ∃ symbolic target hosts,
        lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
        FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
        PreservesTrackedReuseExecution program entryName target hosts) := by
  intro universal
  obtain ⟨symbolic, target, hosts, lowered, valid, adapted, resolved, preserves⟩ :=
    universal decSource.1 decSource.2
  obtain ⟨kind, selected, object⟩ := coreResultKind (decl := decDecl) rfl
  have equal := Except.ok.inj (lowered.symm.trans (decLowered selected))
  subst symbolic
  have targetEq := decAdapt object adapted
  have hostEq := decResolve valid resolved
  subst target
  subst hosts
  obtain ⟨heap, word, witness, related, fields, installed, clear, budget, args, fails⟩ := decInput
  have invoked := preserves (decl := decDecl) (args := #[.object (.heap 0), nat 7])
    related fields installed clear args budget rfl rfl (by cbv) decBudget
  exact decTraps fails invoked

end FirBlueprint.Targets.ReuseFragment
