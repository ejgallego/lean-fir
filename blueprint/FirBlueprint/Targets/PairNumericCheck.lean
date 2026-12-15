import FirBlueprint.Targets.PairScheduleHostIndices
import FirBlueprint.Targets.PairScheduleCountNumeric
import FirBlueprint.Targets.PairScheduleDispatchNumeric
import FirBlueprint.Targets.PairScheduleAdapter
import FirBlueprint.Targets.PairScheduleMultiplicity
import FirBlueprint.Targets.PairSymbolicCheck
import FirBlueprint.Targets.PairCountPath

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}


/-- The actual call indices, retaining one witness per scheduled operation,
including repeated calls to the same host. -/
structure ScheduleIndices (q : Invocation) where
  /-- Matcher index before the first capture for the projection. -/
  projMatch0 : Nat
  /-- Index of the partial application for the projection. -/
  projPartial : Nat
  /-- Matcher index after one capture for the projection. -/
  projMatch1 : Nat
  /-- Index of the captured field read for the projection. -/
  projField : Nat
  /-- Matcher index before the first capture for the entry function. -/
  mainMatch0 : Nat
  /-- Index of the partial application for the entry function. -/
  mainPartial : Nat
  /-- Matcher index after one capture for the entry function. -/
  mainMatch1 : Nat
  /-- Index of the captured field read for the entry function. -/
  mainField : Nat
  /-- Update call indices in execution order. Repetitions are retained. -/
  counts : List Nat
  /-- The compiler resolves the zero-capture matcher for the projection at this index. -/
  hProjMatch0 : callIndex? q.symbolicModule (.runtime (.closureMatches `project 2 0)) =
    some projMatch0
  /-- The compiler resolves the partial application for the projection at this index. -/
  hProjPartial : callIndex? q.symbolicModule (.runtime (partialOp `project)) =
    some projPartial
  /-- The compiler resolves the one-capture matcher for the projection at this index. -/
  hProjMatch1 : callIndex? q.symbolicModule (.runtime (.closureMatches `project 2 1)) =
    some projMatch1
  /-- The compiler resolves the field projection for the projection at this index. -/
  hProjField : callIndex? q.symbolicModule (.runtime (fieldOp `project)) =
    some projField
  /-- The compiler resolves the zero-capture matcher for the entry function at this index. -/
  hMainMatch0 : callIndex? q.symbolicModule (.runtime (.closureMatches `main 2 0)) =
    some mainMatch0
  /-- The compiler resolves the partial application for the entry function at this index. -/
  hMainPartial : callIndex? q.symbolicModule (.runtime (partialOp `main)) =
    some mainPartial
  /-- The compiler resolves the one-capture matcher for the entry function at this index. -/
  hMainMatch1 : callIndex? q.symbolicModule (.runtime (.closureMatches `main 2 1)) =
    some mainMatch1
  /-- The compiler resolves the field projection for the entry function at this index. -/
  hMainField : callIndex? q.symbolicModule (.runtime (fieldOp `main)) =
    some mainField
  /-- Pointwise lookup evidence for the entire update sequence. -/
  paired : List.Forall₂
    (fun step id => callIndex? q.symbolicModule
      (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
    q.steps counts

/-- Numeric code for the whole entry, from capture through return. -/
def ScheduleIndices.body {q : Invocation} (i : ScheduleIndices q) : Wasm.Program :=
  [.localGet 0, .call i.projPartial, .localSet 2] ++
    i.counts.flatMap (fun id => [Wasm.Instruction.localGet 2, .call id]) ++
    dispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
      i.mainMatch0 i.mainPartial i.mainMatch1 i.mainField q.symbolicModule.imports.size ++
    [.localSet 3, .localGet 3, .ret]

/-- Every scheduled entry adapts to numeric code with the indicated call targets. -/
theorem numeric_schedule :
    ∃ i : ScheduleIndices q, instructions q.symbolicModule (entryRow q.steps) []
      (entryRow q.steps).body = .ok i.body := by
  obtain ⟨a, b, d, e, f, g, h, j, ha, hb, hd, he, hf, hg, hh, hj, disp⟩ :=
    q.instructions_dispatch_symbolicModule
  obtain ⟨ids, paired, counts⟩ := q.schedule_countCode_adapt_symbolicModule
  refine ⟨⟨a, b, d, e, f, g, h, j, ids, ha, hb, hd, he, hf, hg, hh, hj, paired⟩, ?_⟩
  have capture : instructions q.symbolicModule (entryRow q.steps) []
      [.localGet u, .call (.runtime (partialOp `project)), .localSet c] =
        .ok [.localGet 0, .call b, .localSet 2] := by
    have hu : findFVar? ((entryRow q.steps).params.toList ++ (entryRow q.steps).locals.toList) u =
        some 0 := rfl
    have hc : findFVar? ((entryRow q.steps).params.toList ++ (entryRow q.steps).locals.toList) c =
        some 2 := rfl
    have get : instruction q.symbolicModule (entryRow q.steps) [] (.localGet u) =
        .ok (.localGet 0) := by simp only [instruction, hu, pure, Except.pure]
    have put : instruction q.symbolicModule (entryRow q.steps) [] (.localSet c) =
        .ok (.localSet 2) := by simp only [instruction, hc, pure, Except.pure]
    simp only [instructions, get, put, q.instruction_call_runtime_of_callIndex hb,
      Bind.bind, Except.bind, pure, Except.pure]
  change instructions _ _ _ ([_ , _, _] ++ countCode q.steps ++ dispatch ++
    [.localSet r, .localGet r, .ret]) = _
  simp only [instructions_append, capture, counts, disp, q.return_tail_adapted,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Only physical validation of the concrete code remains to obtain a checked
compilation, including resolution of the generated import table in order. -/
theorem schedule_accepted
    (physical : ∀ i : ScheduleIndices q, (q.physicalModule i.body).validate = .ok ()) :
    ∃ compiled, checkUnifiedCompilation q.source = .ok compiled ∧
      compiled.symbolic = q.symbolicModule ∧
      compiled.hosts.hosts.map (·.key) = q.symbolicModule.imports.toList.map (·.key) ∧
      ∃ i : ScheduleIndices q, compiled.target.wasmModule = q.physicalModule i.body := by
  obtain ⟨i, tape⟩ := q.numeric_schedule
  obtain ⟨target, adapted, wasm⟩ := q.adapt_symbolicModule q.schedule_valid tape (physical i)
  obtain ⟨hosts, resolved, keys⟩ := q.resolved_schedule q.schedule_valid
  refine ⟨⟨q.symbolicModule, target, hosts⟩, ?_, rfl, keys, i, wasm⟩
  simp [checkUnifiedCompilation, q.lowered_schedule.1, adapted, resolved,
    Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

/-- The index width is controlled by distinct count operations. Repetition
increases the length of the path without requiring more imports. -/
theorem distinct_count_path {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled)
    (bound : 8 + q.steps.eraseDups.length ≤ UInt32.size)
    (ha : q.a.toNat ≤ maxImmediatePayload) (hb : q.b.toNat ≤ maxImmediatePayload) :
    ∃ ctx, ∃ spec : ConcreteSupportedExport q.source ctx (body q.steps) compiled.symbolic
        (entryRow q.steps) compiled.target compiled.hosts "main",
      ctx.closureCandidates? = none ∧ q.Captured spec ∧
      ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
        (initialStore compiled.symbolic compiled.target.wasmModule) q.inputs
        (RefinedReturnPost q.consumed q.answer .tobject []) := by
  obtain ⟨ctx, row, spec, _, _, kind, table, entry⟩ := q.generated_entry checked ha hb
  have same := Except.ok.inj ((compilationEquations checked).1.symm.trans q.lowered_schedule.1)
  have fits : compiled.symbolic.imports.size ≤ UInt32.size := by
    rw [same, q.imports_size_eq]
    exact bound
  have path := q.capture_path spec row.contextCaches fits entry
  exact ⟨ctx, spec, table, path, path.export table kind⟩
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
