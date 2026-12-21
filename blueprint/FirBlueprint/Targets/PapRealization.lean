import FirBlueprint.Targets.PapCallerCode
import FirBlueprint.Targets.PapReceiverCode
import FirBlueprint.Targets.PapInstalledIds
import FirBlueprint.Targets.PapVoidOperands
import FirBlueprint.Targets.PipelineArity
import FirTalos.ConcreteRuntimeAlignment
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-!
# Build a physical named-call witness from a lowered invocation

Begin before evaluating the partial application. Recover the instruction
stream on each side of the named call, including the receiver's first box.
The caller's continuation and the rest of the receiver remain arbitrary.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open private findFVar?_kind_of_findLocalKind?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

/-- Any context whose local row is `functionBindings sf` (in particular
`loweredContext`) is automatically layout-aligned with `sf`. -/
theorem localLayoutAligned_of_localKinds
    {ctx : Fir.Wasm.Context} {sf : Fir.Wasm.Function}
    (eq : ctx.localKinds = functionBindings sf) :
    LocalLayoutAligned ctx sf := by
  intro id k hit
  unfold Fir.Wasm.getLocal at hit
  cases h : findLocalKind? ctx.localKinds id with
  | none => simp [h] at hit
  | some k' =>
    simp only [h, Except.ok.injEq, Prod.mk.injEq] at hit
    rw [hit.2, eq] at h
    exact findFVar?_kind_of_findLocalKind? h

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
  {h : NamedHop a} {n : UInt64}
  {ctx : Fir.Wasm.Context} {filter : Option (Array Name)}
  {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
  {labels : LabelContext} {target : Wasm.Program}

/-- The capture layout is sized by the number of values. A void parameter
uses one erased slot, even when its operand began as a variable. -/
theorem Capture.fieldCount (a : Capture s fn d ks caps)
    {raw : List Fir.Wasm.Instruction} {fields : Array AbiKind}
    (program : ctx.program = s.program)
    (row : compilePartialArguments ctx d a.args = .ok (raw, fields)) :
    fields.size = caps.size := by
  have params : declarationParameterKinds? ctx.program d = some ks := program.symm ▸ a.params
  have operands := papOperands_typed params a.allocate.2.2 row a.read
  obtain ⟨_, _, compiled, read⟩ := operands _ _ row a.short.le
  exact (compileArgs_size_of_ok compiled).trans (evalArgs_size_of_ok read).symm

/-- Generate both halves of a physical hop. Its invocation is fixed by
construction. The two residual programs are still tied to their original
source continuations. No precomputed PAP, retain, named or box row is needed. -/
theorem NamedHop.realize (h : NamedHop a) (start : HopStart s)
    {ck : AbiKind} {box : LCNF.LetDecl .impure} {x : FVarId}
    {tail : LCNF.Code .impure}
    (unique : s.program.NamesUnique)
    (lowered : lowerWithClosureTargetFilter s.program filter = .ok start.sm)
    (code : CodeAdapted start.ctx start.sm start.caller start.labels (.let a.decl a.cont) target)
    (closure : Fir.Wasm.getLocal start.ctx a.decl.fvarId = .ok (.localGet a.decl.fvarId, ck))
    (size : ConcreteLocalFrameAligned start.caller s.runtime s.env start.initial start.ls start.w)
    (imports : start.sm.imports.size ≤ UInt32.size)
    (arity : d.params.size < UInt32.size)
    (space : start.initial.host.runtime.heap.AddressSpaceBudget
      ((ClosureLayout.ofCaptures a.actual).allocationBytes + boxScalarAllocationBytes))
    (body : h.body = .let box tail)
    (boxVal : box.value = .box LCNF.ImpureType.uint64 x)
    (arg : lookup h.env x = some (.scalar (.uint64 n))) :
    ∃ rows : HopRows h n start,
      let p := rows.hop
      ∃ j rest recv after,
        findFVar? (functionBindings start.caller) h.decl.fvarId = some j ∧
        CodeAdapted start.ctx start.sm start.caller start.labels h.cont rest ∧
        target = p.code ++ .localSet j :: rest ∧
        start.sm.functions[p.call - start.m.wasmModule.imports.length]? = some recv ∧
        recv.name = h.receiver.name ∧
        recv.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId) ∧
        findFVar? (functionBindings recv) box.fvarId = some p.dst ∧
        CodeAdapted (loweredContext s.program filter recv) start.sm recv [] tail after ∧
        p.receiver.body = [.localGet p.input, .call p.boxId, .localSet p.dst] ++
          (after ++ functionTerminal start.sm recv) ∧
        (∀ rk, effectiveDeclarationResultKind? h.receiver = some rk →
          p.receiver.results.length = 1) := by
  obtain ⟨raw, fields, captures, pap, slot, kind, _, _, partials, operands,
      papIndex, binder, more, rfl⟩ := a.adaptedPap start.program code
  obtain ⟨retain, _, retained, call, rfl⟩ :=
    h.pass.adapted h.control start.aligned binder closure more
  obtain ⟨_, _, named, index, j, rest, args, compiled, namedIndex, pos, cont, rfl⟩ :=
    h.adaptedCall start.program call
  obtain ⟨recv, receiver, boxKind, input, boxId, dst, after, atR, name, found, params,
      _, _, inputValue, boxIndex, dest, next, layout, results⟩ :=
    h.receiverBox unique lowered start.adapted namedIndex body boxVal arg
  have resources : ClosureResources start.initial.host.runtime.heap start.initial.host.closureDispatch
      start.initial.host.closureDescriptors fn d.params.size fields boxScalarAllocationBytes := by
    refine ⟨arity, ?_, ?_⟩
    · rw [← start.dispatch, ← start.descriptors]
      exact papIds_of_call lowered papIndex (start.dispatch.trans start.installed)
        (start.descriptors.trans start.layouts) imports
    · have length : fields.size = a.actual.size := by
        rw [a.fieldCount start.program partials, evalArgs_size_of_ok a.read]
        exact (supportedArgumentKinds_size_of_some a.classified).symm
      simpa only [ClosureLayout.ofCaptures, length] using space
  let rows : HopRows h n start := {
    raw, fields, captures, partialArgs := partials, operands, kind, pap, papIndex
    slot, binder, retain, retained, named, namedArgs := ⟨_, _, args, compiled⟩
    call := index, namedIndex, receiver, found, input, inputValue
    boxId, boxKind, boxIndex, dst, fits := size.validIndex binder, resources }
  exact ⟨rows, j, rest, recv, after, pos, cont, by simp [rows, HopRows.hop, NumericHop.code],
    atR, name, params, dest, next, layout, results⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
