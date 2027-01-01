module

public import FirTalos.HostedScalarNullary
import all FirTalos.HostedScalarPrefix
import all FirTalos.HostedConstants
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all FirTalos.HostedBackend

/-!
# A cached evaluator is an ordinary returning Wasm call

A miss runs the nullary evaluator under the cache guard's label. The
callee's local variables disappear at return. Its caller keeps every
operand below the single result, every enclosing frame and the store.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private scalar_progress from FirTalos.HostedScalarPrefix
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private split_program from FirTalos.HostedContinuation
open private return_source return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
  {body : Spec.Code} {code : List Fir.Wasm.Instruction} {n count : Nat}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {wm : Wasm.Module} {env : Wasm.HostEnv Host} {time : Nat}
  {store : Wasm.Store Host} {initial : StructuredWasmState Host}
  {ls caller : Wasm.Locals} {program outer rest : Wasm.Program} {am : AddrMap}
  {ty : ScalarType} {s : Spec.ScalarValue .bits32} {c : ConcreteValue}
  {rt : Spec.Runtime .bits32}
  {frames : List (Spec.Frame .bits32)} {saved : List StructuredWasmFrame}

private theorem scalar_unique {other : ConcreteValue}
    (left : SpecValueRel am c (.scalar s)) (right : SpecValueRel am other (.scalar s)) :
    c = other := by
  cases left <;> cases right <;> rfl

private theorem evaluator_return {i : Nat}
    (get : ls.get i = some (physicalOfLane c.toLaneValue)) (empty : ls.values = [])
    (reached : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (.localGet i :: .ret :: outer),
        .call 1 caller.values caller rest :: saved⟩) :
    atTime (returnMachine cache trap wm env) initial (time + 3) =
      .inr ⟨store, .running {caller with
        values := physicalOfLane c.toLaneValue :: caller.values} rest, saved⟩ := by
  have load : Wasm.execOne 1 wm store ls (.localGet i) env =
      .Fallthrough store {ls with values := [physicalOfLane c.toLaneValue]} := by
    simp only [Wasm.execOne.eq_def, get, empty]
  rw [atTime_succ, atTime_succ, atTime_succ, reached]
  simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, load]
  rfl

/-- A scalar evaluator returns to the suspended caller at the precise
source result. The induction is over the evaluator, independent of the
shape or depth of the suspended call stack. -/
theorem ScalarBody.resumeCaller
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc body,frames,rt⟩)
    (result : sc.result = some (.scalar ty))
    (returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + count + 1) =
        .inr ⟨.ret (.scalar s),frames,rt⟩)
    (related : SpecValueRel am c (.scalar s))
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = [])
    (targetAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (program ++ outer), .call 1 caller.values caller rest :: saved⟩) :
    atTime (returnMachine cache trap wm env) initial (time + 2 * count + 3) =
      .inr ⟨store, .running {caller with
        values := physicalOfLane c.toLaneValue :: caller.values} rest, saved⟩ := by
  induction chain generalizing n time sc ls code program with
  | done x =>
    obtain ⟨kept,v,step,_⟩ := scalar_return evidence sourceAt rfl result
    obtain ⟨v',read,eq⟩ := return_source rfl kept step
    cases eq
    rw [Nat.add_zero, Spec.atTime, sourceAt] at returned
    change Spec.step .. = _ at returned
    rw [step] at returned
    cases returned
    obtain ⟨other,loc,val⟩ := image.reads trivial read
    cases scalar_unique related val
    obtain ⟨i,slot,physical⟩ := image.physical loc
    rw [return_compiled compiled] at emitted
    rw [return_adapted emitted slot] at targetAt
    exact evaluator_return (c := c) physical empty targetAt
  | @bind d lit tail count rhs scalar _ ih =>
    obtain ⟨next,step⟩ := scalar_progress evidence sourceAt rfl rhs scalar
    obtain ⟨_,_,head,compiledRest,rfl⟩ := compileCode_let_inv compiled
    obtain ⟨_,last,part,emittedRest,rfl⟩ := split_program emitted
    obtain ⟨_,v,rfl,_,valueEq,stepEq⟩ := step_literal rhs rfl step head
    obtain ⟨idx,_,z,heapEq,val,found,rfl,push⟩ := scalar_shape am scalar valueEq part
    rw [heapEq] at stepEq
    subst next
    have reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail,frames,rt⟩ := by
      rw [Spec.atTime, sourceAt]
      exact step
    let trace := fun s : Wasm.Store Host => s.host.runtime.trace
    let classify := classifyHeapTrap (viewEvents id) trap
    let callers := StructuredWasmFrame.call 1 caller.values caller rest :: saved
    obtain ⟨_,exec⟩ := Push.step (initial := store) hostedAtomic trace (readReturn cache)
      classify push (fun _ => rfl) (fun _ => rfl) wm env ls (.localSet idx :: (last ++ outer)) callers
    obtain ⟨out,update,pars,locals,stack,_,assign⟩ :=
      assign_step hostedAtomic trace (readReturn cache) classify found ls
        (by simpa using image.shape) rfl (physicalOfLane z.toLaneValue) wm env store
        (last ++ outer) callers
    have later : atTime (returnMachine cache trap wm env) initial (time+2) =
        .inr ⟨store,.running out (last ++ outer), callers⟩ := by
      rw [atTime_succ, atTime_succ, targetAt]
      simp only [returnMachine, List.cons_append, List.nil_append]
      dsimp only [trace,classify,callers] at exec
      rw [exec]
      exact assign (time+1)
    have updated := image.assign found (.refl _) val update pars locals
    have complete : LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out :=
      { updated with reads := fun _ read => updated.reads (.inr trivial) read }
    rw [show n + (count+1) = n + 1 + count by omega] at returned
    rw [show time + 2 * (count+1) = time + 2 + 2 * count by omega]
    exact ih reached result returned compiledRest emittedRest complete (stack.trans empty) later

open private list_mapM_getElem? from FirTalos.HostedBackend

/-- Source row facts for the evaluator selected by a cache guard. The
ordinary adapter and function lookup supply the executable call target. -/
structure CacheEvaluator (src : Fir.Wasm.Module) (name : Name) (body : Spec.Code) : Prop where
  internal : findImportTarget? src (.declaration name) = none
  row : ∃ i fn ctx, src.functions.findIdx? (·.name == name) = some i ∧
    src.functions[i]? = some fn ∧ fn.params = #[] ∧ fn.results.size = 1 ∧
    compileCode ctx body = .ok fn.body

/-- Resolve the declaration selected by the adapter, push its call frame,
execute its body and return to the cache publication sequence. -/
theorem CacheEvaluator.invoke {name : Name} {id : Nat} {target : AdaptedModule}
    {spell : Name → String}
    (row : CacheEvaluator src name body)
    (adapted : adapt src spell = .ok target)
    (called : callIndex? src (.declaration name) = some id)
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code {result := some (.scalar ty)} body,frames,rt⟩)
    (returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + count + 1) =
        .inr ⟨.ret (.scalar s),frames,rt⟩)
    (related : SpecValueRel am c (.scalar s))
    (atCall : atTime (returnMachine cache trap target.wasmModule env) initial time =
      .inr ⟨store, .running caller (.call id :: rest), saved⟩) :
    atTime (returnMachine cache trap target.wasmModule env) initial
        (time + (1 + 2 * count + 3)) =
      .inr ⟨store, .running {caller with
        values := physicalOfLane c.toLaneValue :: caller.values} rest, saved⟩ := by
  obtain ⟨internal, i, f, context, lookup, atRow, nullary, one, compiled⟩ := row
  simp [callIndex?, internal, findFunctionTarget?, lookup] at called
  subst id
  obtain ⟨_,mapped,layout⟩ := adapt_preserves_module_layout adapted
  obtain ⟨callee,placed,translated⟩ := list_mapM_getElem? mapped
    (show src.functions.toList[i]? = some f by simpa using atRow)
  have nargs : target.wasmModule.imports.length = src.imports.size :=
    adapt_preserves_import_count adapted
  have localCall : target.wasmModule.imports[src.imports.size + i]? = none :=
    List.getElem?_eq_none_iff.mpr (by omega)
  have selected : target.wasmModule.funcs[src.imports.size + i -
      target.wasmModule.imports.length]? = some callee := by
    rw [nargs, Nat.add_sub_cancel_left, layout]
    exact placed
  obtain ⟨program, emitted, bodyEq, zero, resultArity, locals⟩ :
      ∃ program, instructions src f [] f.body = .ok program ∧
        callee.body = program ++ functionTerminal src f ∧ callee.numParams = 0 ∧
        callee.results.length = 1 ∧ callee.locals.length = f.locals.size := by
    unfold FirTalos.function at translated
    cases program : instructions src f [] f.body <;>
      simp [program, bind, Except.bind, pure, Except.pure] at translated
    subst callee
    exact ⟨_,rfl,rfl,by simp [Wasm.Function.numParams, nullary],by simp [one],by simp⟩
  have image : LocalImage am ({result := some (.scalar ty)} : Spec.Scope .bits32)
      (fun _ => True) f (callee.toLocals []) := by
    refine ⟨fun _ => none, ?_, ?_, ?_⟩
    · simp [nullary, Wasm.Function.toLocals, locals]
    · intro x v _ read
      simp [Spec.Scope.get, Spec.need] at read
    · intro _ _ loc
      contradiction
  have entered : atTime (returnMachine cache trap target.wasmModule env) initial (time+1) =
      .inr ⟨store, .running (callee.toLocals []) (program ++ functionTerminal src f),
        .call 1 caller.values caller rest :: saved⟩ := by
    rw [atTime_succ, atCall]
    simp [returnMachine, targetStepWithTerminal, localCall, selected, zero, bodyEq, resultArity]
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact chain.resumeCaller evidence sourceAt rfl returned related compiled emitted image rfl entered

end FirTalos.HostedSteps
