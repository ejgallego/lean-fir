import FirBlueprint.Targets.TerminalReturn
import FirBlueprint.Targets.ObjectCallOperands
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.CompiledPapRcReapplyReturn
import FirBlueprint.Targets.UnifiedFragmentFunctions

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A test on the ownership schedules and the syntax of the first application.
The initial store has no prior heap objects. -/
def ReapplyEntryBudget (owners remaining uses : Nat) : Prop :=
  (0 < uses → 1 < owners → owners - 1 + uses < UInt32.size) ∧
  (1 < remaining → 0 < uses → 1 < owners)

/-- With no prior allocations, all heap references in the combined row
are uses of the first binder. No positivity or freshness premise needed. -/
theorem reapply_entry_iff
    {w : RefinementWitness} {heap : MemoryState}
    {sf : Fir.Wasm.Function} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {fixed args : Array (LCNF.Arg .impure)} {captures values : Array Value}
    (invariant : LiveHeapRel heap w {})
    (frame : EnvLocalsRelated w (functionBindings sf) env locals)
    (evaluated : evalArgs env fixed = .ok captures)
    (supplied : evalArgs (bind env id (.object (.heap 0))) args = .ok values)
    (owners remaining : Nat) :
    (ReapplyRoom {} owners remaining captures values ↔ ReapplyEntryBudget owners remaining (binderUses id args)) ∧
    (EnlargedLive {} owners captures values ↔ (0 < binderUses id args → 1 < owners)) := by
  have empty (l : Nat) : Value.object (.heap l) ∉ captures.toList :=
    fun h => Nat.not_lt_zero _ (heapArgumentsBeforeNext invariant frame evaluated _ h)
  have occurrences : values.toList.countP (retainsLocation 0) = binderUses id args :=
    freshArgumentCount invariant frame supplied
  have used : Value.object (.heap 0) ∈ values.toList ↔ 0 < binderUses id args := by
    rw [← occurrences, Nat.pos_iff_ne_zero, ne_eq, retainCount_eq_zero, not_not]
  simp [ReapplyRoom, ReapplyEntryBudget, EnlargedCounts, EnlargedLive, empty, used, occurrences]

/-- A supplied row must refine the actual callback starting at a given
offset. Neither lookup success nor the existence of a viable call is implicit. -/
def RowFitsAt (program : Fir.LeanIR.ImpureProgram) (target : LCNF.Decl .impure)
    (locals : LocalKinds) (offset : Nat) (args : Array (LCNF.Arg .impure)) : Prop :=
  ∀ params row,
    declarationParameterKinds? program target = some params →
    args.mapM (supportedArgKind? locals) = some row →
    kindsRefine row (params.extract offset (offset + args.size)) = true

/-- At a checked unfiltered entry, underapply and then saturate a
parameter projection. Both calls use the validated local table and the
actual prefix length. A syntactic count of the first binder's uses
determines survival. The final value determines precisely when the
declared return condition follows from the physical return. -/
theorem checked_reapply_return
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl last : LCNF.LetDecl .impure}
    {fixed args lastArgs : Array (LCNF.Arg .impure)} {id : FVarId}
    {steps later : List (Bool × Nat)} {owners remaining reserve : Nat}
    {entryKind callKind lastKind : AbiKind}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    {provider : ConcreteExternalImpl}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps
        (.let decl (rcPrefix decl.fvarId later (.let last (.return last.fvarId)))))))
    (entryResult : abiKind? entry.type = .ok (some entryKind))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (again : last.value = .fvar decl.fvarId lastArgs)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok callKind)
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (lastType : checkedAbiKind last.type = .ok lastKind)
    (objectResult : lastKind.isObjectLike = true → lastKind = .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (projection : target.value = .code (.return id))
    (targetResult : ∃ kind, abiKind? target.type = .ok (some kind) ∧ kind.refines lastKind = true)
    (nonempty : args.isEmpty = false)
    (more : lastArgs.isEmpty = false)
    (rowFits : CallRowFits program entry target pap.fvarId inputKinds fixed args)
    (lastFits : RowFitsAt program target
      (insertLocal (insertLocal (semanticParameterLocalKinds entry.params.toList inputKinds.toList)
        pap.fvarId .tobject) decl.fvarId callKind) (fixed.size + args.size) lastArgs)
    (saturation : fixed.size + args.size + lastArgs.size = target.params.size)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (positive : actuals.isEmpty = false)
    (inputsRelated : ConstructorArgumentsRelated
      (initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors)
      inputKinds.toList inputs.reverse actuals.toList)
    (balance : rcBalance 1 steps = some owners)
    (nextBalance : rcBalance 1 later = some remaining)
    (budget : ReapplyEntryBudget owners remaining (binderUses pap.fvarId args))
    (arityFits : target.params.size < UInt32.size)
    (size : compiled.symbolic.imports.size ≤ UInt32.size)
    (fits : heapBase +
      (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * fixed.size) +
        (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes *
          (fixed.size + args.size)) + reserve)) ≤ wordModulus) :
    lastKind.leanCompatible entryKind = true ∧
    ∃ (env : Env) (captures values lastValues : Array Value),
      bindParams entry.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      evalArgs (bind env pap.fvarId (.object (.heap 0))) args = .ok values ∧
      evalArgs (bind (bind env pap.fvarId (.object (.heap 0)))
        decl.fvarId (.object (.heap 1))) lastArgs = .ok lastValues ∧
      ∃ (value : Value) (final : RuntimeState) (next : Wasm.Store Host)
          (nextWitness : RefinementWitness) (physical : Wasm.Value),
        ProjectedValue program target id (captures ++ values ++ lastValues) value ∧
        ((0 < binderUses pap.fvarId args → 1 < owners) ↔
          ∀ l, Value.object (.heap l) ∈ (captures ++ values).toList →
            ∃ c, findCell? final.heap l = some c ∧ c.live = true) ∧
        findCell? final.heap 1 =
          some { semanticClosureCell target.name target.params.size (captures ++ values) with
            rc := remaining - 1, live := decide (1 < remaining) } ∧
        findCell? final.heap 0 =
          some (cellAfterTake remaining (captures ++ values) 0
            { semanticClosureCell target.name target.params.size captures with
              rc := owners - 1, live := decide (1 < owners) }) ∧
        final.nextLocation = 2 ∧
        ExecutionState provider final next nextWitness reserve ∧
        PhysicalValueRel nextWitness lastKind physical value ∧
        (∀ externals fuel obs,
          runProgram fuel externals program entry.name actuals = .done obs ↔
            steps.length + later.length + 11 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
        (∀ externals fuel,
          (∃ st, runProgram fuel externals program entry.name actuals =
            .outOfFuel st) ↔ fuel < steps.length + later.length + 11) ∧
        (∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
          entry.name.toString (initialStore compiled.symbolic compiled.target.wasmModule provider)
          (inputs ++ callerTail) (ExactReturnPost next physical callerTail)) ∧
        ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
          entry.name.toString (initialStore compiled.symbolic compiled.target.wasmModule provider)
          (inputs ++ tail) (RefinedReturnPost final value entryKind tail) ↔
            (entryKind = .object → ∃ l, value = .object (.heap l)) ∧
            (entryKind = .tagged → ∃ n, value = .object (.tagged n)) := by
  obtain ⟨context, sf, row, spec, entryEq, sameFn, _, unfiltered, index, _⟩ :=
    NamedEntry.named_generated_export flow checked entryFound entryCode entryResult
  have found : context.program.findDecl? target.name = some target := by
    rw [spec.contextProgram, targetFound]
  have known' : declarationParameterKinds? program spec.sourceDeclaration = some inputKinds := by
    rw [entryEq, known]
  obtain ⟨env, captures, fixedCode, fields, newCode, newKinds, params, bound, fresh,
      evaluated, supplied, fixedCompiled, newCompiled, parameters, erased,
      fixedRefine, newRefine, bytes, rest⟩ :=
    classified_call_operands spec.toConcreteSupportedFunction producer call papType found
      (by rw [spec.contextProgram, entryEq]; exact rowFits) known' inputsRelated
  obtain ⟨values, arguments⟩ := supplied (.object (.heap 0))
  have covered := ((LocalsBound.of_bindParams bound inputKinds).insert pap.fvarId .tobject
    (.object (.heap 0))).insert decl.fvarId callKind (.object (.heap 1))
  have paramsAt : declarationParameterKinds? program target = some params := by
    rw [← spec.contextProgram]; exact parameters
  obtain ⟨kind, lastCode, lastKinds, typed, _, lastRow, compiledLast, done⟩ :=
    (rest _ callType).counts.call again
  obtain ⟨lastValues, read⟩ := covered.evalArgs lastRow
  rw [entryEq] at lastRow
  have refineLast := lastFits params lastKinds paramsAt lastRow
  cases Except.ok.inj (lastType.symm.trans typed)
  have compatible := done.returned (declared := entryKind) spec.sourceResultSelected
    (by rw [entryEq]; exact entryResult)
  obtain ⟨frame, _⟩ := generatedEntryFrame row known (by rw [← entryEq]; exact bound) inputsRelated
  rw [← sameFn] at frame
  have arity := declarationParameterKinds?_size_of_some parameters
  have count : captures.size + newKinds.size = fixed.size + args.size := by
    rw [evalArgs_size_of_ok evaluated, compileArgs_size_of_ok newCompiled]
  have width : (captures ++ values).size = fixed.size + args.size := by
    rw [Array.size_append, evalArgs_size_of_ok evaluated, evalArgs_size_of_ok arguments]
  rw [saturation, ← arity, ← width] at refineLast
  have under : fixed.size + args.size ≤ target.params.size := by
    rw [← saturation]
    exact Nat.le_add_right _ _
  let space := (ClosureLayout.ofCaptures fields).allocationBytes +
    ((ClosureLayout.ofCaptures (params.extract 0 (captures.size + newKinds.size))).allocationBytes +
      reserve)
  obtain ⟨state, aligned⟩ := papInitial_state compiled.symbolic compiled.target.wasmModule
    context.program provider space (by
      simpa only [space, ClosureLayout.ofCaptures, bytes, Array.size_extract, arity,
        count, Nat.min_eq_right under, Nat.min_eq_left under, Nat.sub_zero] using fits)
  obtain ⟨guard, alive⟩ :=
    reapply_entry_iff state.related.heap frame.related evaluated arguments owners remaining
  obtain ⟨_, declared, result⟩ := targetResult
  obtain ⟨_, effective, refines⟩ := effectiveDeclarationResultKind?_of_abiKind? target declared
  obtain ⟨value, final, next, w, physical, selected, live, second, first, _, cursor, post,
      _, _, _, _, _, repr, run, timeout, exactRun, _⟩ :=
    compiledPap_rc_reapply_return (runtime := {}) (provider := provider) (reserve := reserve)
      (names := none) producer found papType (.inr rfl) fixedCompiled erased evaluated arityFits
      parameters fixedRefine unfiltered trivial call nonempty spec positive bound index known'
      inputsRelated balance nextBalance callType heapCall newCompiled arguments newRefine again
      more lastType compiledLast read saturation refineLast projection effective
      (FirTalos.Concrete.AbiKind.refines_trans refines result) (fun _ _ => .inr objectResult)
      (guard.mpr budget) aligned rfl rfl size state
  rw [entryEq] at run timeout bound
  rw [spec.contextProgram] at selected
  refine ⟨compatible, env, captures, values, lastValues, bound, fresh, evaluated, arguments, read,
    value, final, next, w, physical, selected, alive.symm.trans live, second, first, cursor, post,
    repr, run, timeout, exactRun, ?_⟩
  exact fun tail => compatible_export_iff compatible post.related post.clear repr (exactRun tail)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
