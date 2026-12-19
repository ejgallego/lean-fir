import FirBlueprint.Targets.PapExclusiveTake
import FirBlueprint.Targets.ClosureSelection
import FirBlueprint.Targets.ClosureCompiledSite
import FirBlueprint.Targets.GeneratedUnderapplicationDispatch
import FirBlueprint.Targets.PapResultSlot

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A strict application of a closure held in any caller local.
The successful source take fixes the parent and captures. The three
source steps preserve the join environment and outer frames. The
generated dispatch allocates the enlarged closure at the same frontier
and carries the proof of the remaining code back through the let.
The row excludes its own address and can be taken immediately. -/
theorem compiledUnderapplication_step
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure}
    {sourceEnv : Env} {closureId : FVarId} {loc : Location}
    {captures : Array Value} {provider : ConcreteExternalImpl} {before consumed : RuntimeState}
    {store : Wasm.Store Host} {locals : Wasm.Locals} {w : RefinementWitness} {reserve : Nat}
    {k : LCNF.Code .impure} {code : Wasm.Program}
    (targetFound : context.program.findDecl? target.name = some target)
    {decl : LCNF.LetDecl .impure} {args : Array (LCNF.Arg .impure)}
    {newCode : List Fir.Wasm.Instruction}
    {params newKinds : Array AbiKind} {callKind : AbiKind} {values : Array Value}
    {names : Option (Array Name)}
    (parameters : declarationParameterKinds? context.program target = some params)
    (candidates : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (allowed : names.elim True (fun ns => ns.contains target.name = true))
    (call : decl.value = .fvar closureId args)
    (nonempty : args.isEmpty = false)
    (adapted : CodeAdapted context sm sf labels (.let decl k) code)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs sourceEnv args = .ok values)
    (under : captures.size + newKinds.size < params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
    (closureLookup : lookup sourceEnv closureId = some (.object (.heap loc)))
    (taken : takeClosureApplication before loc =
      .ok (consumed, target.name, target.params.size, captures))
    (capacity : CaptureRoom before loc captures)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated w (functionBindings sf) sourceEnv locals)
    (aligned : ClosureAllocationsAbiAligned context.program w)
    (dispatch : w.closureDispatch = sm.closureDispatch)
    (descriptors : w.closureDescriptors = sm.closureDescriptors)
    (size : sm.runtimeOperations.size ≤ UInt32.size)
    (state : ExecutionState provider before store w
      ((ClosureLayout.ofCaptures
        (params.extract 0 (captures.size + newKinds.size))).allocationBytes + reserve)) :
    let final := semanticClosureResult consumed target.name target.params.size (captures ++ values)
    let finalEnv := bind sourceEnv decl.fvarId (.object (.heap consumed.nextLocation))
    ∃ (rest : Wasm.Program) (next : Wasm.Store Host) (updated : Wasm.Locals)
        (nextWitness : RefinementWitness),
      consumed.nextLocation = before.nextLocation ∧
      (∀ l, Value.object (.heap l) ∈ (captures ++ values).toList →
        l < consumed.nextLocation) ∧
      (∃ after, takeClosureApplication final consumed.nextLocation =
        .ok (after, target.name, target.params.size, captures ++ values)) ∧
      ExecutionState provider final next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      w.Extends nextWitness ∧
      HeaderCapacityTransport store.host.runtime.heap next.host.runtime.heap w ∧
      (functionBindings sf).length = updated.params.length + updated.locals.length ∧
      FirTalos.Concrete.StateRelated sf final finalEnv next updated nextWitness ∧
      CodeAdapted context sm sf labels k rest ∧
      ∀ (externals : ExternalImpl),
        (∀ joins frames, ExecSteps externals 3
          { program := context.program, control := .code (.let decl k), env := sourceEnv,
            runtime := before, joins, frames }
          { program := context.program, control := .code k, env := finalEnv,
            runtime := final, joins, frames }) ∧
        ∀ tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            final finalEnv k rest next updated nextWitness tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            before sourceEnv (.let decl k) code store locals w tail Q := by
  have arity := declarationParameterKinds?_size_of_some parameters
  obtain ⟨callSource, tailSource, callCode, rest, j', callCompiled, tailCompiled,
      callAdapted, tailAdapted, secondFound, bodyEq⟩ :=
    FirTalos.Concrete.CodeAdapted.let_eq adapted
  obtain ⟨selected, members⟩ := closureSelection_of_lookup candidates targetFound allowed
  obtain ⟨site, _, argsEq, closure, semantic, resultKind, _⟩ :=
    closureSite_of_compile call nonempty callCompiled closureLookup arguments
      callKindEq callSlot (fun {_} h => members _ h)
  have siteArgs := site.argumentsCompiled
  rw [argsEq, newCompiled] at siteArgs
  have kinds : site.argumentKinds = newKinds :=
    (congrArg Prod.snd (Except.ok.inj siteArgs)).symm
  obtain ⟨j, slot, _, valid, _⟩ :=
    papResult_slot (decl := decl) (locals := locals) spec callSlot lengths
  cases Option.some.inj (slot.symm.trans secondFound)
  obtain ⟨next, updated, nextWitness, cursor, earlier, table, desc, post, abi, growth, frame, width, step⟩ :=
    generatedUnderapplication_dispatch spec site callCompiled callAdapted selected parameters
      (by rw [kinds]; exact under) (by rw [resultKind]; exact heapCall)
      (by rw [kinds]; exact newRefine) closure slot valid envRelated taken capacity aligned
      dispatch descriptors size (by rw [kinds]; exact state)
  rw [semantic, arity] at post step
  rw [semantic] at earlier
  obtain ⟨direct, _⟩ :=
    papExclusive_take consumed target.name target.params.size (captures ++ values)
  refine ⟨rest, next, updated, nextWitness, cursor, earlier, ⟨_, direct⟩, post, abi, table,
    desc, growth, frame,
    lengths.trans width.symm, (step rejectExternals k).2.2.1,
    ⟨tailSource, tailCompiled, tailAdapted⟩, ?_⟩
  intro externals
  constructor
  · rw [← arity] at taken
    have run := underapplicationSource_three site closure targetFound parameters
      (by rw [kinds]; exact under) taken externals k
    rw [semantic, arity] at run
    exact run
  · intro tail Q continued
    rw [bodyEq]
    exact FirTalos.Concrete.codeWP_callLet callCompiled callAdapted slot (step externals k) continued

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
