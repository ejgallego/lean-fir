import FirBlueprint.Targets.CompiledPapRcCall
import FirBlueprint.Targets.CompiledProjectionStep

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A generated PAP followed by checked ownership operations and a
saturated projection reaches the continuation in five source steps
plus the schedule. The sole allocation is the PAP. A shared parent
keeps its remaining owners and the captures gain their exact counts. -/
theorem compiledPap_rc_project
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {witness : RefinementWitness}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {steps : List (Bool × Nat)} {owners : Nat} {k : LCNF.Code .impure} {code : Wasm.Program}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (resultCompiled : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
    (heapResult : papKind = .object ∨ papKind = .tobject)
    (row : PapOperands context target fixed env captures fields)
    (evaluated : evalArgs env fixed = .ok captures)
    (arityFits : target.params.size < UInt32.size)
    {decl : LCNF.LetDecl .impure} {args : Array (LCNF.Arg .impure)}
    {newCode : List Fir.Wasm.Instruction}
    {params newKinds : Array AbiKind} {callKind : AbiKind} {values : Array Value}
    {names : Option (Array Name)}
    (parameters : declarationParameterKinds? context.program target = some params)
    (fixedRefine : kindsRefine fields (params.extract 0 fields.size) = true)
    (candidates : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (allowed : names.elim True (fun ns => ns.contains target.name = true))
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    (adapted : CodeAdapted context sm sf labels
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) code)
    (balance : rcBalance 1 steps = some owners)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    {id : FVarId} {res : AbiKind}
    (projection : target.value = .code (.return id))
    (effective : effectiveDeclarationResultKind? target = some res)
    (result : res.refines callKind = true)
    (safe : ∀ kind, findLocalKind? (semanticParameterLocalKinds target.params.toList
      params.toList) id = some kind → kind.refines res = true ∨
        (callKind.isObjectLike = true → callKind = .tobject))
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (saturated : captures.size + newKinds.size = params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size params.size) = true)
    (refs : 1 < owners → ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (bounds : RetainCounts runtime captures.toList)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) env locals)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes + reserve)) :
    let middleEnv := bind env pap.fvarId (.object (.heap runtime.nextLocation))
    ∃ (value : Value) (calleeEnv : Env) (rest : Wasm.Program) (final : RuntimeState)
        (next : Wasm.Store Host) (updated : Wasm.Locals) (nextWitness : RefinementWitness),
      let finalEnv := bind middleEnv decl.fvarId value
      bindParams target.params (captures ++ values) = .ok calleeEnv ∧
      lookup calleeEnv id = some value ∧
      ProjectedValue context.program target id (captures ++ values) value ∧
      (captures.size < target.params.size ∧ ∃ before, (∀ impl, ExecSteps impl (1 + steps.length)
        { program := context.program, control := .code (.let pap (rcPrefix pap.fvarId steps (.let decl k)))
          env, runtime }
        { program := context.program, control := .code (.let decl k), env := middleEnv,
          runtime := before }) ∧
        takeClosureApplication before runtime.nextLocation =
          .ok (final, target.name, target.params.size, captures)) ∧
      findCell? final.heap runtime.nextLocation =
        some { semanticClosureCell target.name target.params.size captures with
          rc := owners - 1, live := decide (1 < owners) } ∧
      (∀ l cell, findCell? runtime.heap l = some cell → cell.live = true →
        findCell? final.heap l = some (cellAfterTake owners captures l cell)) ∧
      final.nextLocation = runtime.nextLocation + 1 ∧
      ExecutionState provider final next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      FirTalos.Concrete.StateRelated sf final finalEnv next updated nextWitness ∧
      CodeAdapted context sm sf labels k rest ∧
      ∀ (externals : ExternalImpl),
        (ExecSteps externals (steps.length + 5)
          { program := context.program, control := .code (.let pap (rcPrefix pap.fvarId steps (.let decl k)))
            env, runtime }
          { program := context.program, control := .code k, env := finalEnv, runtime := final }) ∧
        ∀ tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            final finalEnv k rest next updated nextWitness tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            runtime env (.let pap (rcPrefix pap.fvarId steps (.let decl k)))
            code
            initial locals witness tail Q := by
  obtain ⟨strict, before, store, middleLocals, midWitness, callBody, atCall, cursor, same,
      callState, midAbi, grew, firstFrame, lengths', middleRelated, callBodyOk,
      prefixRun, prefixWP⟩ :=
    compiledPap_rc_prefix spec producer targetFound kindEq resultCompiled heapResult row
      evaluated arityFits parameters fixedRefine adapted balance lengths envRelated
      aligned dispatch descriptors size state
  have fixedOld := heapArgumentsBeforeNext state.related.heap envRelated evaluated
  have absent : Value.object (.heap runtime.nextLocation) ∉ captures.toList :=
    fun h => Nat.lt_irrefl _ (fixedOld _ h)
  obtain ⟨preserve, capacity⟩ := papFresh_captures absent bounds same
  have positive : 0 < owners := (rcBalance_accounting Nat.zero_lt_one (by decide) balance).1
  obtain ⟨consumed, taken⟩ :=
    (takeClosureApplication_iff atCall rfl rfl).mpr
      ⟨.inl positive, fun _ many => preserve (refs many)⟩
  obtain ⟨old, children⟩ := rcCall_cells atCall rfl taken absent
  obtain ⟨value, calleeEnv, rest, next, updated, binding, read, position, post, frame,
      related, tailAdapted, run⟩ :=
    compiledProjection_step spec targetFound parameters candidates allowed call nonempty
      callBodyOk callKindEq callSlot projection effective result safe newCompiled
      arguments saturated newRefine (lookup_bind_self _ _ _) taken capacity
      lengths' middleRelated midAbi callState
  refine ⟨value, calleeEnv, rest, consumed, next, updated, midWitness, binding, read,
    position, ⟨strict, before, prefixRun, taken⟩, old, ?_, (closureTake_frame taken).1.trans cursor, post, midAbi,
    grew.closureDispatch.trans dispatch, grew.closureDescriptors.trans descriptors,
    grew, HeaderCapacityTransport.transAcross firstFrame (WitnessTransport.ofExtension grew)
      frame, related, tailAdapted, ?_⟩
  · intro l c found _
    have earlier := state.related.heap.locationsBeforeNext _ _ found
    have prior : findCell? before.heap l = some c := by
      rw [same l (Nat.ne_of_lt earlier)]
      simp [semanticClosureResult, findCell?, Nat.ne_of_gt earlier, found]
    simpa only [prior, Option.map_some] using children l (Nat.ne_of_lt earlier)
  intro externals
  obtain ⟨source, wp⟩ := run externals
  constructor
  · rw [show steps.length + 5 = 1 + steps.length + 4 by omega]
    exact appendSourceSteps (prefixRun externals) (source [] [])
  · exact fun tail Q h => prefixWP tail Q (wp tail Q h)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
