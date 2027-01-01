module

public import Fir.Compiler.HeapBoxes
public import FirTalos.HostedBindings
public import FirTalos.HostedSteps

/-!
# Checked scalar boxes on the hosted machine

The source box step fixes the payload and destination binding. Its compiled
local read, concrete boxing import and local write form a three-step target
segment for any scalar lane.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

variable {E R : Type} {isAtomic : Wasm.Instruction → Bool}
  {trace : Wasm.Store Host → Array E} {world : Wasm.Store Host → Nat}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
  {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {labels : LabelContext}
  {program : Wasm.Program} {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
  {fn : Fir.Wasm.Function} {initial : Wasm.Store Host}
  {ls out : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
  {tables : ClosureTables} {m m' : AddrMap} {need : FVarId → Prop}
  {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
  {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
  {st next : Spec.State .bits32} {decl : LCNF.LetDecl .impure}
  {type : Expr} {x : FVarId} {tail : Spec.Code}

private theorem local_get_step
    {store : Wasm.Store Host} {index : Nat} {value : Wasm.Value}
    (get : ls.get index = some value)
    (getAtomic : isAtomic (.localGet index) = true)
    (wm : Wasm.Module) (env : Wasm.HostEnv Host)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    let before : StructuredWasmState Host :=
      ⟨store, .running ls (.localGet index :: rest), frames⟩
    let after : StructuredWasmState Host :=
      ⟨store, .running {ls with values := value :: ls.values} rest, frames⟩
    StructuredWasmStep wm env before after ∧
      ∀ time, targetStepWithTerminal isAtomic trace terminal classify wm env time before = .inr after := by
  have executed : Wasm.execOne 1 wm store ls (.localGet index) env =
      .Fallthrough store {ls with values := value :: ls.values} := by
    simp only [Wasm.execOne.eq_def, get]
  refine ⟨.atomic (by trivial) executed, ?_⟩
  intro time
  simp [targetStepWithTerminal, getAtomic, executed]

/-- A checked box binding reaches the target continuation after one local
read, one concrete boxing import and the destination local write. `outputFits`
is exactly the `RC.fits` guard used by the Tier 1 `.box` leaf. -/
theorem box_segment
    {entry : Name} {oracle : Spec.ExternalOracle .bits32} {input : SourceInput} {n : Nat}
    (small : SmallRun mod oracle entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (boxed : decl.value = .box type x)
    (outputType : ImpureType)
    (outputTypeEq : ImpureType.ofExpr? decl.type = some outputType)
    (outputFits : ∀ scalar, sc.get x = .ok (.scalar scalar) →
      Spec.RC.fits (Spec.RC.boxType .bits32 scalar.type) outputType)
    (annotation : ∀ scalar, sc.get x = .ok (.scalar scalar) →
      ImpureType.ofExpr? type = some (.scalar scalar.type))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (rel : HeapRel tables st.rt.heap initial.host.runtime.heap m)
    (budget : WithinCharge initial.host.runtime.heap st.rt.heap)
    (image : LocalImage m sc need fn ls)
    (operandNeeded : need x)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (setAtomic : ∀ index, isAtomic (.localSet index) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    Nonempty (SegmentAdvance (target := structuredTargetTraceMachineWithTerminal isAtomic
      trace world terminal classify target.wasmModule hosts.env law)
      (BindingAfter tables st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩) := by
  obtain ⟨scalar, value, get, scalarAnnotation, payload, state⟩ :=
    Fir.Wasm.Concrete.SpecHeap.step_box boxed outputType outputTypeEq outputFits
      annotation ctrl step
  obtain ⟨scalarKind, resultKind, compiledLocal, compiledKind, compiledResult, codeShape⟩ :=
    Fir.Wasm.Concrete.SpecHeap.compiled_box boxed compiled
  have exactKind : scalarKind = (boxKind scalar).abiKind :=
    Except.ok.inj (compiledKind.symm.trans
      (Fir.Wasm.Concrete.SpecHeap.checked_box_scalar_kind scalarAnnotation))
  subst scalarKind
  have codeEq : code =
      [.localGet x, .call (.runtime (.box (boxKind scalar).abiKind resultKind))] :=
    codeShape
  let op : RuntimeOp := .box (boxKind scalar).abiKind resultKind
  obtain ⟨concreteValue, localValue, scalarRel⟩ := image.reads operandNeeded get
  obtain ⟨sourceIndex, sourceFound, physicalValue⟩ := image.physical localValue
  have loaded : instruction source fn labels (.localGet x) = .ok (.localGet sourceIndex) := by
    simp [FirTalos.instruction, sourceFound, pure, Except.pure]
  have loadCode : instructions source fn labels [.localGet x] = .ok [.localGet sourceIndex] := by
    simp [FirTalos.instructions, loaded, Bind.bind, Except.bind, pure, Except.pure]
  have fullCode : instructions source fn labels
      ([.localGet x] ++ [.call (.runtime op), .localSet decl.fvarId]) = .ok program := by
    simpa [op, codeEq] using emitted
  have appendAdapt := instructions_append source fn labels [.localGet x]
    [.call (.runtime op), .localSet decl.fvarId]
  rw [loadCode] at appendAdapt
  simp only [Bind.bind, Except.bind] at appendAdapt
  have suffixAdapted : ∃ suffix,
      instructions source fn labels [.call (.runtime op), .localSet decl.fvarId] = .ok suffix ∧
      program = [.localGet sourceIndex] ++ suffix := by
    cases suffixResult : instructions source fn labels
        [.call (.runtime op), .localSet decl.fvarId] with
    | error error =>
        rw [suffixResult] at appendAdapt
        rw [appendAdapt] at fullCode
        simp at fullCode
    | ok suffix =>
        refine ⟨suffix, rfl, ?_⟩
        rw [appendAdapt, suffixResult] at fullCode
        exact Except.ok.inj fullCode.symm
  obtain ⟨suffix, suffixAdapted, programEq⟩ := suffixAdapted
  obtain ⟨callIndex, destIndex, called, destFound, suffixShape⟩ :=
    adapted_call_set (op := op) (source := source) (fn := fn)
      (labels := labels) (x := decl.fvarId) suffixAdapted
  have postAdapted : instructions source fn labels
      [.call (.runtime op), .localSet decl.fvarId] =
        .ok [.call callIndex, .localSet destIndex] := by
    simpa [suffixShape] using suffixAdapted
  have wholeAdapted := instructions_append_of_success loadCode postAdapted
  have programShape : program = [.localGet sourceIndex, .call callIndex, .localSet destIndex] := by
    rw [programEq, suffixShape]
    simp
  let beforeLoad : StructuredWasmState Host :=
    ⟨initial, .running ls (program ++ rest), frames⟩
  let afterLoad : StructuredWasmState Host :=
    ⟨initial, .running {ls with values := physicalOfLane concreteValue.toLaneValue :: ls.values}
      (.call callIndex :: .localSet destIndex :: rest), frames⟩
  have first := local_get_step (trace := trace) (terminal := terminal)
    (classify := classify) (store := initial) physicalValue (getAtomic sourceIndex)
      target.wasmModule hosts.env (.call callIndex :: .localSet destIndex :: rest) frames
  have firstPath : StructuredWasmStep target.wasmModule hosts.env beforeLoad afterLoad := by
    simpa [beforeLoad, afterLoad, programShape] using first.1
  have firstRun : ∀ j, targetStepWithTerminal isAtomic trace terminal classify
      target.wasmModule hosts.env j beforeLoad = .inr afterLoad := by
    simpa [beforeLoad, afterLoad, programShape] using first.2
  have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inr next := by
    rw [Spec.atTime, reached]
    exact step
  obtain ⟨mem, addr, m', concreteRun, ext, heap, charge, valueRel⟩ :=
    Payload.run_of_small (p := .box scalar) (rel := rel) (budget := budget)
      (small := small) (reached := reachedNext) (source := payload)
  have inputKind : (boxInput scalar).kind = boxKind scalar := boxInput_kind scalar
  have laneEq : concreteValue.toLaneValue = (boxInput scalar).lane :=
    scalar_lane scalarRel
  have decoded : decodeBoxedScalar (boxKind scalar)
      (physicalOfLane concreteValue.toLaneValue) = .ok (boxInput scalar) := by
    rw [← inputKind, laneEq]
    exact decodeBoxedScalar_physicalOfLane (boxInput scalar)
  have invoke : (boxFn (boxKind scalar) resultKind).invoke initial
      [physicalOfLane concreteValue.toLaneValue] =
        .Return [.i32 (UInt32.ofNat addr.value)] (replaceHeap initial mem) := by
    have runBox : boxScalar initial.host.runtime.heap (boxInput scalar) = .ok (mem, addr) := by
      simpa only [Payload.run] using concreteRun
    unfold boxFn boxStep
    simp [decoded, runBox, clearFailure, replaceHeap]
  have selected : FirTalos.Concrete.hostFn? op = some (boxFn (boxKind scalar) resultKind) := by
    simp [op]
  obtain ⟨destIndex', out, destFound', update, pars, locals, stack, _callPath, callRun⟩ :=
    call_set (trace := trace) (isAtomic := isAtomic)
      (terminal := terminal) (classify := classify) adapted resolved postAdapted selected
      (by simp [op, RuntimeOp.signature]) (by simp [op, RuntimeOp.signature]) invoke
      ls image.shape setAtomic rest frames
  have sameIndex : destIndex' = destIndex :=
    Option.some.inj (destFound'.symm.trans destFound)
  subst destIndex'
  let after : StructuredWasmState Host :=
    ⟨replaceHeap initial mem, .running out rest, frames⟩
  have done : atTime (targetStepWithTerminal isAtomic trace terminal classify
      target.wasmModule hosts.env) beforeLoad 3 = .inr after := by
    have atOne : atTime (targetStepWithTerminal isAtomic trace terminal classify
        target.wasmModule hosts.env) beforeLoad 1 = .inr afterLoad := by
      rw [atTime_succ]
      simpa using firstRun 0
    have endpoint := callRun beforeLoad 1 atOne
    simpa [after] using endpoint
  have related : BindingAfter tables st sc decl.fvarId tail m need fn initial ls rest frames
      next after := by
    refine ⟨value, out, m', state, rfl, rfl, stack, ?_, ext, heap, valueRel,
      ⟨image.assign destFound ext charge update pars locals⟩⟩
    right
    simp [after, replaceHeap, clearFailure]
  have advance := advanceOfTime law (by decide : 0 < 3) done related time
  exact ⟨advance⟩

end FirTalos.HostedSteps
