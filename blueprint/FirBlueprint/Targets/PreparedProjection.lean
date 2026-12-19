import FirBlueprint.Targets.CheckedProjectionReturn
import FirBlueprint.Targets.EmbedRows
import FirBlueprint.Targets.EmbedResult
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry


/-- Prepare the arguments and run a checked saturated projection. The byte
bound includes both input promotion and the closure. Every input tag
remains readable. The selected value also decodes if it is a tag.
The public return postcondition requires a shape check only for a
precise object result. -/
theorem checked_prepared_projection
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {id : FVarId}
    {steps : List (Bool × Nat)} {owners reserve : Nat}
    {entryKind callKind : AbiKind}
    {actuals : Array Value} {inputKinds : Array AbiKind}
    {provider : ConcreteExternalImpl}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))))
    (entryResult : abiKind? entry.type = .ok (some entryKind))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (callType : checkedAbiKind decl.type = .ok callKind)
    (objectResult : callKind.isObjectLike = true → callKind = .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (projection : target.value = .code (.return id))
    (targetResult : ∃ kind, abiKind? target.type = .ok (some kind) ∧ kind.refines callKind = true)
    (nonempty : args.isEmpty = false)
    (rowFits : CallRowFits program entry target pap.fvarId inputKinds fixed args)
    (saturation : fixed.size + args.size = target.params.size)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (positive : actuals.isEmpty = false)
    (typed : SemanticValuesAtAbi inputKinds.toList actuals.toList)
    (portable : ∀ v ∈ actuals.toList, Portable v)
    (balance : rcBalance 1 steps = some owners)
    (arityFits : target.params.size < UInt32.size)
    (size : compiled.symbolic.imports.size ≤ UInt32.size)
    (fits : heapBase + (rowBytes actuals.toList +
      (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * fixed.size) +
        reserve)) ≤ wordModulus) :
    let start := initialStore compiled.symbolic compiled.target.wasmModule provider
    ∃ (heap : MemoryState) (inputs : List Wasm.Value),
      embedInputs? program entry actuals start.host.runtime.heap = some (heap, inputs) ∧
      heap.heapCursor = heapBase + rowBytes actuals.toList ∧
    ∃ (env : Env) (captures values : Array Value),
      bindParams entry.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      evalArgs (bind env pap.fvarId (.object (.heap 0))) args = .ok values ∧
      let final : RuntimeState :=
        { heap := [(0, { semanticClosureCell target.name target.params.size captures with
            rc := owners - 1, live := decide (1 < owners) })]
          nextLocation := 1 }
      ∃ (value : Value) (next : Wasm.Store Host) (nextWitness : RefinementWitness)
          (physical : Wasm.Value),
        ProjectedValue program target id (captures ++ values) value ∧
        ExecutionState provider final next nextWitness reserve ∧
        (∀ (i : Nat) (tag : UInt64), actuals[i]? = some (.object (.tagged tag)) →
          ∃ word : Word32, inputs.reverse[i]? = some (.i32 (UInt32.ofNat word.value)) ∧
            readTag next.host.runtime.heap word = .ok tag) ∧
        (∀ tag, value = .object (.tagged tag) →
          ∃ word : Word32, physical = .i32 (UInt32.ofNat word.value) ∧
            readTag next.host.runtime.heap word = .ok tag) ∧
        PhysicalValueRel nextWitness callKind physical value ∧
        (∀ externals fuel obs,
          runProgram fuel externals program entry.name actuals = .done obs ↔
            steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
        (∀ externals fuel,
          (∃ state, runProgram fuel externals program entry.name actuals =
            .outOfFuel state) ↔ fuel < steps.length + 8) ∧
        (∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
          (replaceHeap start heap) (inputs ++ callerTail)
          (ExactReturnPost next physical callerTail)) ∧
        (∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
          (replaceHeap start heap) (inputs ++ tail) (RefinedReturnPost final value entryKind tail) ↔
          (entryKind = .object → ∃ l, value = .object (.heap l)) ∧
          (entryKind = .tagged → ∃ n, value = .object (.tagged n))) ∧
        ((projectedKind? program target id).any (·.refines entryKind) = true →
          ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule entry.name.toString
            (replaceHeap start heap) (inputs ++ tail) (RefinedReturnPost final value entryKind tail)) := by
  obtain ⟨initial, abi⟩ :=
    papInitial_state compiled.symbolic compiled.target.wasmModule program provider _ fits
  obtain ⟨heap, inputs, w, encoded, cursor, ext, keep, ready, row⟩ :=
    embedRow?_of_typed typed portable initial
  refine ⟨heap, inputs, by unfold embedInputs?; rw [known]; exact encoded,
    cursor, ?_⟩
  obtain ⟨compatible, env, captures, values, bound, fresh, captured, supplied, value, next, witness,
      physical, selected, state, grows, repr, returned, cutoff, exported⟩ :=
    checked_projection_return_at (reserve := reserve) checked flow entryFound entryCode
      entryResult producer call papType callType objectResult targetFound projection targetResult
      nonempty rowFits saturation known positive row balance arityFits size
      ready (abi.ofPersistent keep) ext.closureDispatch ext.closureDescriptors
  refine ⟨env, captures, values, bound, fresh, captured, supplied, value, next, witness,
    physical, selected, state, ?_, ?_, repr, returned, cutoff, exported,
    fun tail => compatible_export_iff compatible state.related state.clear repr (exported tail),
    fun fits tail => selected.exported fits state.related state.clear repr (exported tail)⟩
  · intro i tag h
    obtain ⟨_, word, _, _, atIndex, read⟩ :=
      embedRow_tagged_readTag_witnessExtension row grows state.related.heap
        (i := i) (n := tag) (by simpa using h)
    exact ⟨word, atIndex, read⟩
  · intro tag eq
    rw [eq] at repr
    have obj : callKind.isObjectLike = true := by cases repr.semanticValueAtAbi <;> rfl
    rw [objectResult obj] at repr
    exact ObjectBoundary.Shape.physicalValueRel_tagged_readTag (flag := false)
      state.related.heap repr

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
