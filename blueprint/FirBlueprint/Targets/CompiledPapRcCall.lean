import FirBlueprint.Targets.PapCompileInversion
import FirBlueprint.Targets.RcPrefixSimulation
import FirBlueprint.Targets.RcCallCells
import FirBlueprint.Targets.RcCaptureTransport
import FirBlueprint.Targets.CompiledPapCall
import FirBlueprint.Targets.PapVoidOperands

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Concatenation preserves the exact number of interpreter transitions. -/
theorem appendSourceSteps {impl : ExternalImpl} {a b c : MachineState} {m n : Nat}
    (xs : ExecSteps impl m a b) (ys : ExecSteps impl n b c) :
    ExecSteps impl (m + n) a c := by
  induction xs with
  | refl => simpa only [Nat.zero_add] using ys
  | step step _ ih => rw [Nat.succ_add]; exact .step step (ih ys)


/-- Execute a generated PAP and a checked ownership schedule up to
an arbitrary continuation. Both underapplication and saturated dispatch
can start from this same state. The only allocation is the fresh PAP. -/
theorem compiledPap_rc_prefix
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
    {params : Array AbiKind}
    (parameters : declarationParameterKinds? context.program target = some params)
    (fixedRefine : kindsRefine fields (params.extract 0 fields.size) = true)
    (adapted : CodeAdapted context sm sf labels
      (.let pap (rcPrefix pap.fvarId steps k)) code)
    (balance : rcBalance 1 steps = some owners)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) env locals)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes + reserve)) :
    let middleEnv := bind env pap.fvarId (.object (.heap runtime.nextLocation))
    let created := semanticClosureResult runtime target.name target.params.size captures
    captures.size < target.params.size ∧
    ∃ (before : RuntimeState) (store : Wasm.Store Host) (middleLocals : Wasm.Locals)
        (midWitness : RefinementWitness) (callBody : Wasm.Program),
      findCell? before.heap runtime.nextLocation =
        some { semanticClosureCell target.name target.params.size captures with rc := owners } ∧
      before.nextLocation = runtime.nextLocation + 1 ∧
      (∀ y, y ≠ runtime.nextLocation → findCell? before.heap y = findCell? created.heap y) ∧
      ExecutionState provider before store midWitness reserve ∧
      ClosureAllocationsAbiAligned context.program midWitness ∧
      witness.Extends midWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap store.host.runtime.heap witness ∧
      (functionBindings sf).length = middleLocals.params.length + middleLocals.locals.length ∧
      EnvLocalsRelated midWitness (functionBindings sf) middleEnv middleLocals ∧
      CodeAdapted context sm sf labels k callBody ∧
      (∀ externals, ExecSteps externals (1 + steps.length)
        { program := context.program, control := .code (.let pap (rcPrefix pap.fvarId steps k))
          env, runtime }
        { program := context.program, control := .code k, env := middleEnv, runtime := before }) ∧
        ∀ tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            before middleEnv k callBody store middleLocals midWitness tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            runtime env (.let pap (rcPrefix pap.fvarId steps k)) code
            initial locals witness tail Q := by
  obtain ⟨papSource, bodySource, papCode, bodyCode, i', compiled, bodyCompiled, papAdapted,
      bodyAdapted, firstFound, codeEq⟩ := FirTalos.Concrete.CodeAdapted.let_eq adapted
  obtain ⟨actual, _, _, _, found, _, fewer, _⟩ := papCompile_invert producer compiled
  cases Option.some.inj (found.symm.trans targetFound)
  have strict : captures.size < target.params.size := by
    rw [evalArgs_size_of_ok evaluated]
    exact fewer
  have compatible : ∀ ks, declarationParameterKinds? context.program target = some ks →
      kindsRefine fields (ks.extract 0 fields.size) = true := by
    intro ks h
    cases Option.some.inj (parameters.symm.trans h)
    exact fixedRefine
  obtain ⟨i, mid, middleLocals, midWitness, firstSlot, lengths', midState, midAbi,
      grew, middleRelated, firstFrame, firstStep⟩ :=
    compiledPap_dispatch_via spec producer targetFound compiled papAdapted kindEq resultCompiled
      heapResult row evaluated arityFits compatible lengths envRelated aligned
      dispatch descriptors size state
  cases Option.some.inj (firstSlot.symm.trans firstFound)
  let cell := semanticClosureCell target.name target.params.size captures
  have inserted : findCell?
      (semanticClosureResult runtime target.name target.params.size captures).heap
      runtime.nextLocation = some cell := by
    simp [semanticClosureResult, findCell?, cell]
  have kindOk : papKind.refines .tobject = true := by
    rcases heapResult with rfl | rfl <;> rfl
  have bound : lookupValue (bind env pap.fvarId (.object (.heap runtime.nextLocation)))
      pap.fvarId = .ok (.object (.heap runtime.nextLocation)) := by
    simp [lookupValue]
  have prefixAdapted : CodeAdapted context sm sf labels
      (rcPrefix pap.fvarId steps k) bodyCode :=
    ⟨bodySource, bodyCompiled, bodyAdapted⟩
  obtain ⟨before, store, callBody, atCall, cursor, same, callState, rcFrame, callBodyOk,
      rcRun, rcWP⟩ :=
    rcPrefix_simulates spec resultCompiled kindOk bound middleRelated prefixAdapted
      inserted rfl rfl balance midState
  refine ⟨strict, before, store, middleLocals, midWitness, callBody, atCall, cursor, same,
    callState, midAbi, grew, HeaderCapacityTransport.transAcross firstFrame
      (WitnessTransport.ofExtension grew) rcFrame, lengths', middleRelated, callBodyOk, ?_, ?_⟩
  · intro externals
    exact appendSourceSteps (papSource_one (runtime := runtime) producer evaluated targetFound
      strict externals (rcPrefix pap.fvarId steps k)) (rcRun externals)
  · intro tail Q continueWP
    rw [codeEq]
    exact FirTalos.Concrete.codeWP_callLet compiled papAdapted firstSlot
      (firstStep rejectExternals (rcPrefix pap.fvarId steps k)) (rcWP tail Q continueWP)

/-- Execute a creation and an underapplication separated by a finite
sequence of increments and decrements on the new closure. Recover each
let and the intervening imports from adaptation of the entire program.
The final heap records the exact outcome at every previously live cell. -/
theorem compiledPap_rc_underapply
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
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (under : captures.size + newKinds.size < params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
    (refs : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (bounds : ∀ loc c, Value.object (.heap loc) ∈ captures.toList →
      findCell? runtime.heap loc = some c → c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) env locals)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes +
        ((ClosureLayout.ofCaptures (params.extract 0 (captures.size + newKinds.size))).allocationBytes +
          reserve))) :
    let middleEnv := bind env pap.fvarId (.object (.heap runtime.nextLocation))
    let finalEnv := bind middleEnv decl.fvarId (.object (.heap (runtime.nextLocation + 1)))
    ∃ (rest : Wasm.Program) (final : RuntimeState) (next : Wasm.Store Host)
        (updated : Wasm.Locals) (nextWitness : RefinementWitness),
      findCell? final.heap runtime.nextLocation =
        some { semanticClosureCell target.name target.params.size captures with
          rc := owners - 1, live := decide (1 < owners) } ∧
      (∀ l cell, findCell? runtime.heap l = some cell → cell.live = true →
        findCell? final.heap l = some (cellAfterTake owners captures l cell)) ∧
      findCell? final.heap (runtime.nextLocation + 1) =
        some (semanticClosureCell target.name target.params.size (captures ++ values)) ∧
      final.nextLocation = runtime.nextLocation + 2 ∧
      ExecutionState provider final next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      FirTalos.Concrete.StateRelated sf final finalEnv next updated nextWitness ∧
      CodeAdapted context sm sf labels k rest ∧
      ∀ (externals : ExternalImpl),
        (ExecSteps externals (steps.length + 4)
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
  have arity := declarationParameterKinds?_size_of_some parameters
  obtain ⟨_, before, store, middleLocals, midWitness, callBody, atCall, cursor, same,
      callState, midAbi, grew, firstFrame, lengths', middleRelated, callBodyOk,
      prefixRun, prefixWP⟩ :=
    compiledPap_rc_prefix spec producer targetFound kindEq resultCompiled heapResult row
      evaluated arityFits parameters fixedRefine adapted balance lengths envRelated
      aligned dispatch descriptors size state
  obtain ⟨callSource, tailSource, callCode, rest, j', callCompiled, tailCompiled,
      callAdapted, tailAdapted, secondFound, bodyEq⟩ :=
    FirTalos.Concrete.CodeAdapted.let_eq callBodyOk
  obtain ⟨selected, members⟩ := closureSelection_of_lookup candidates targetFound allowed
  obtain ⟨site, _, argsEq, closure, semantic, resultKind, _⟩ :=
    closureSite_of_compile call nonempty callCompiled (lookup_bind_self _ _ _) arguments
      callKindEq callSlot (fun {_} h => members _ h)
  have siteArgs := site.argumentsCompiled
  rw [argsEq, newCompiled] at siteArgs
  have kinds : site.argumentKinds = newKinds :=
    (congrArg Prod.snd (Except.ok.inj siteArgs)).symm
  have fresh : findCell? runtime.heap runtime.nextLocation = none := by
    cases h : findCell? runtime.heap runtime.nextLocation with
    | none => rfl
    | some c => exact (Nat.lt_irrefl _ (state.related.heap.locationsBeforeNext _ c h)).elim
  have absent := rcCapture_notCaptured_of_none refs fresh
  obtain ⟨allocatedRefs, allocatedBounds⟩ :=
    papFresh_captures (fn := target.name) (arity := target.params.size) state.related refs bounds
  obtain ⟨callRefs, callBounds⟩ := rcCapture_transport same absent allocatedRefs allocatedBounds
  have capacity := closureBounds_of_references callState.related callBounds
  obtain ⟨j, secondSlot, _, valid, _⟩ :=
    papResult_slot (decl := decl) (locals := middleLocals) spec callSlot lengths'
  cases Option.some.inj (secondSlot.symm.trans secondFound)
  have operationCount := (runtimeOperations_le_imports
    (LazyCacheGeneratedEnvironment.lower_of_lowerSupported spec.lowered)).trans size
  have budget : ExecutionState provider before store midWitness
      ((ClosureLayout.ofCaptures
        (params.extract 0 (captures.size + site.argumentKinds.size))).allocationBytes + reserve) :=
    by rw [kinds]; exact callState
  have positive : 0 < owners := (rcBalance_accounting Nat.zero_lt_one (by decide) balance).1
  obtain ⟨consumed, next, updated, nextWitness, taken, nextCursor, table, desc, post,
      abi, growth, lastFrame, secondStep⟩ :=
    generatedUnderapplication_dispatch spec site callCompiled callAdapted selected parameters
      (by rw [kinds]; exact under) (by rw [resultKind]; exact heapCall)
      (by rw [kinds]; exact newRefine) closure secondSlot valid middleRelated
      atCall rfl (by rw [arity]; rfl) (.inl positive)
      callRefs capacity midAbi (grew.closureDispatch.trans dispatch)
      (grew.closureDescriptors.trans descriptors) operationCount budget
  rw [arity] at taken
  obtain ⟨old, children⟩ := rcCall_cells atCall rfl rfl positive rfl taken absent
  have atNext : consumed.nextLocation = runtime.nextLocation + 1 := nextCursor.trans cursor
  rw [semantic, arity] at post
  rw [semantic, arity, atNext] at secondStep
  refine ⟨rest, _, next, updated, nextWitness, ?_, ?_, ?_, ?_, post, abi,
    table, desc, grew.trans growth, HeaderCapacityTransport.transAcross firstFrame
      (WitnessTransport.ofExtension grew) lastFrame,
    (secondStep rejectExternals k).2.2.1, ⟨tailSource, tailCompiled, tailAdapted⟩, ?_⟩
  · simp [semanticClosureResult, findCell?, atNext, old]
  · intro l c found live
    have earlier := state.related.heap.locationsBeforeNext _ _ found
    have prior : findCell? before.heap l = some c := by
      rw [same l (Nat.ne_of_lt earlier)]
      simp [semanticClosureResult, findCell?, Nat.ne_of_gt earlier, found]
    have unchanged := children l c (Nat.ne_of_lt earlier) prior live
    have ne : runtime.nextLocation + 1 ≠ l := Nat.ne_of_gt (Nat.lt_succ_of_lt earlier)
    simpa [semanticClosureResult, findCell?, atNext, ne] using unchanged
  · simp [semanticClosureResult, findCell?, atNext]
  · exact congrArg Nat.succ atNext
  intro externals
  have second := secondStep externals k
  constructor
  · have take := taken
    rw [← arity] at take
    have applyCall := underapplicationSource_three site closure targetFound parameters
      (by rw [kinds]; exact under) take externals k
    rw [semantic, arity, atNext] at applyCall
    rw [show steps.length + 4 = 1 + steps.length + 3 by omega]
    exact appendSourceSteps (prefixRun externals) applyCall
  · intro tail Q continued
    apply prefixWP tail Q
    rw [bodyEq]
    exact FirTalos.Concrete.codeWP_callLet callCompiled callAdapted secondSlot second continued


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
