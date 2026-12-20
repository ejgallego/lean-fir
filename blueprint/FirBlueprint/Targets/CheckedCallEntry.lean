import FirBlueprint.Targets.ObjectCallOperands
import FirBlueprint.Targets.NamedGenerated
import FirBlueprint.Targets.UnifiedFragmentFunctions
import FirBlueprint.Targets.PapEntry

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Construct the checked named export, classified PAP/call operand evidence,
entry local frame, and target arity once for any continuation `k` and witness `w`. -/
theorem checked_call_entry
    {program : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {entry target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)} {k : LCNF.Code .impure}
    {steps : List (Bool × Nat)} {entryKind : AbiKind}
    {actuals : Array Value} {inputs : List Wasm.Value} {inputKinds : Array AbiKind}
    {w : RefinementWitness}
    (checked : checkUnifiedCompilation program = .ok compiled)
    (flow : closureFlowSafeProgram program = true)
    (entryFound : program.findDecl? entry.name = some entry)
    (entryCode : entry.value = .code
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))))
    (entryResult : abiKind? entry.type = .ok (some entryKind))
    (producer : pap.value = .pap target.name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papType : checkedAbiKind pap.type = .ok .tobject)
    (targetFound : program.findDecl? target.name = some target)
    (rowFits : CallRowFits program entry target pap.fvarId inputKinds fixed args)
    (known : declarationParameterKinds? program entry = some inputKinds)
    (inputsRelated : ConstructorArgumentsRelated w
      inputKinds.toList inputs.reverse actuals.toList) :
    ∃ (context : Fir.Wasm.Context) (sf : Fir.Wasm.Function)
      (spec : ConcreteSupportedExport program context
        (.let pap (rcPrefix pap.fvarId steps (.let decl k)))
        compiled.symbolic sf compiled.target compiled.hosts entry.name.toString)
      (env : Env) (captures : Array Value)
      (fixedCode : List Fir.Wasm.Instruction) (fields : Array AbiKind)
      (newCode : List Fir.Wasm.Instruction) (newKinds params : Array AbiKind),
      spec.sourceDeclaration = entry ∧
      context.closureCandidates? = none ∧
      context.program.findDecl? target.name = some target ∧
      bindParams spec.sourceDeclaration.params actuals = .ok env ∧
      lookup env pap.fvarId = none ∧
      evalArgs env fixed = .ok captures ∧
      (∀ v, ∃ values, evalArgs (bind env pap.fvarId v) args = .ok values) ∧
      compilePartialArguments context target fixed = .ok (fixedCode, fields) ∧
      compileArgs context args = .ok (newCode, newKinds) ∧
      declarationParameterKinds? context.program target = some params ∧
      (∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
        checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased) ∧
      kindsRefine fields (params.extract 0 fields.size) = true ∧
      kindsRefine newKinds (params.extract captures.size (captures.size + newKinds.size)) = true ∧
      fields.size = fixed.size ∧
      LocalFrame sf w env (spec.targetFunction.toLocals inputs.reverse) ∧
      inputs.length = spec.targetFunction.numParams ∧
      ∀ kind, checkedAbiKind decl.type = .ok kind →
        CheckedLocals program context spec.sourceResultKind
          (insertLocal (insertLocal (semanticParameterLocalKinds spec.sourceDeclaration.params.toList
            inputKinds.toList) pap.fvarId .tobject) decl.fvarId kind) k := by
  obtain ⟨context, sf, row, spec, entryEq, sameFn, _, unfiltered, _, _⟩ :=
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
  obtain ⟨frame, inputSize⟩ :=
    generatedEntryFrame row known (by rw [← entryEq]; exact bound) inputsRelated
  rw [← sameFn] at frame inputSize
  exact ⟨context, sf, spec, env, captures, fixedCode, fields, newCode, newKinds, params,
    entryEq, unfiltered, found, bound, fresh, evaluated, supplied, fixedCompiled, newCompiled,
    parameters, erased, fixedRefine, newRefine, bytes, frame, by simpa using inputSize.symm, rest⟩

/-- Allocation byte sum for an initial partial application followed by an
enlarged closure with `fixed.size + args.size` captures. -/
theorem twoClosure_allocationBytes
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {env : Env} {fixed args : Array (LCNF.Arg .impure)}
    {captures : Array Value} {fields newKinds params : Array AbiKind}
    {newCode : List Fir.Wasm.Instruction} {reserve : Nat}
    (evaluated : evalArgs env fixed = .ok captures)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (parameters : declarationParameterKinds? context.program target = some params)
    (bytes : fields.size = fixed.size)
    (under : fixed.size + args.size ≤ target.params.size) :
    (ClosureLayout.ofCaptures fields).allocationBytes +
      ((ClosureLayout.ofCaptures
        (params.extract 0 (captures.size + newKinds.size))).allocationBytes + reserve) =
    align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * fixed.size) +
      (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes *
        (fixed.size + args.size)) + reserve) := by
  have count : captures.size + newKinds.size = fixed.size + args.size := by
    rw [evalArgs_size_of_ok evaluated, compileArgs_size_of_ok newCompiled]
  have arity := declarationParameterKinds?_size_of_some parameters
  simp only [ClosureLayout.ofCaptures, bytes, Array.size_extract, arity,
    count, Nat.min_eq_left under, Nat.sub_zero]

/-- After binding a fresh heap location in a represented frame, its retain count
and membership in the evaluated argument row both reduce to syntactic uses. -/
theorem freshBinder_mem_iff
    {rt : RuntimeState} {w : RefinementWitness} {heap : MemoryState}
    {sf : Fir.Wasm.Function} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (invariant : LiveHeapRel heap w rt)
    (frame : EnvLocalsRelated w (functionBindings sf) env locals)
    (supplied : evalArgs (bind env id (.object (.heap rt.nextLocation))) args = .ok values) :
    values.toList.countP (retainsLocation rt.nextLocation) = binderUses id args ∧
    (Value.object (.heap rt.nextLocation) ∈ values.toList ↔ 0 < binderUses id args) := by
  have occurrences := freshArgumentCount invariant frame supplied
  refine ⟨occurrences, ?_⟩
  rw [← occurrences, Nat.pos_iff_ne_zero, ne_eq, retainCount_eq_zero, not_not]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
