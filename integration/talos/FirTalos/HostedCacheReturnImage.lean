import FirTalos.HostedCachePublication
import FirTalos.HostedCacheCallee
import FirTalos.HostedReturn
import Fir.Wasm.ValidateLaws

/-!
# Build a cache return from an initializer return image

The callee's ordinary compiled return loads a related result local, executes
Wasm `return`, and pops the internal call frame. The result arrives at the
cache publication sequence without changing the caller's stack prefix or the
cache guard frame.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private return_compiled return_adapted return_source from FirTalos.HostedReturn

variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame}
  {before siteBefore start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome}
  {env : Wasm.HostEnv Host} {time n sourceStart targetStart slot : Nat} {name entry : Name}
  {rt : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ImpureType} {kind : AbiKind}
  {saved : List (Spec.Frame .bits32)}
  {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {rel : E → Observed → Prop}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {s : CacheSite mod tables seed ctx source fn labels stack outer frames sc d tail rt
    siteBefore name slot kind}

open Fir.Compiler.Primitives

theorem CachePayload.ofBinding {am : AddrMap} {c : ConcreteValue} {v : Spec.Value .bits32}
    (val : SpecValueRel am c v)
    (typed : Spec.checkedValue v ty = .ok v)
    (abi : impureTypeToAbiKind? ty = some kind)
    (used : ty ≠ .erased) :
    CachePayload am kind c v := by
  have matched := Spec.RC.HasType.matches typed
  cases v with
  | scalar s =>
    have eq : ty = .scalar s.type := by
      cases ty with
      | scalar t => cases t <;> cases s <;> first | rfl | contradiction
      | _ => contradiction
    subst ty
    have lane : kind = (scalarKind s.type).abiKind := by
      cases s <;> cases abi <;> rfl
    rw [lane]
    exact .scalar val
  | object x =>
    have obj : kind.isObjectLike = true := by
      cases x <;> cases ty <;> first | contradiction | (cases abi; rfl)
    cases val with
    | tagged p b => exact .object obj (.tagged p b)
    | heap l a mapped heap => exact .object obj (.heap l a mapped heap)
  | erased =>
    have obj : kind.isObjectLike = true := by
      cases ty <;> first | contradiction | (cases abi; rfl)
    cases val
    exact .object obj .erased

private theorem advanceSourceAt
    {sourceStart : Spec.State .bits32} {n : Nat} {st next : Spec.State .bits32}
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle sourceStart n = .inr st)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle sourceStart (n + 1) = .inr next := by
  simp [Spec.atTime, reached, step]

/-- Turn a terminating source return inside the actual evaluator's code image
into the `CacheReturn` consumed by publication. The payload and persistence
facts are stated only for the exact result and map found in the return local. -/
theorem CacheReturn.ofReturnImage
    {calleeCtx : Fir.Wasm.Context} {calleeFn : Fir.Wasm.Function}
    {calleeLabelCtx : LabelContext} {calleeLabels : List StructuredWasmFrame}
    {calleeOuter : Wasm.Program} {calleeState retState : Spec.State .bits32}
    {calleeScope : Spec.Scope .bits32} {resultVar : FVarId}
    {value : Spec.Value .bits32} {persisted : Spec.Heap .bits32}
    (current : CodeImage mod tables s.am calleeCtx source calleeFn calleeLabelCtx [] calleeOuter
      (calleeLabels ++
        StructuredWasmFrame.call 1 s.ls.values s.ls s.continuation :: s.guardLabel :: frames)
      view rel calleeState before)
    (returnControl : calleeState.control = .code calleeScope (.return resultVar))
    (sourceFrames : calleeState.frames =
      .cache name :: .bind sc d.fvarId ty tail :: saved)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr calleeState)
    (returnStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle calleeState = .inr retState)
    (kept : KeepsResult calleeScope)
    (getValue : calleeScope.get resultVar = .ok value)
    (typed : Spec.checkedValue value ty = .ok value)
    (abi : impureTypeToAbiKind? ty = some kind)
    (used : ty ≠ .erased)
    (persist : Spec.persistAt calleeState.rt.heap.size calleeState.rt.heap value =
      .ok persisted)
    (cold : EmptySlot before.store name slot kind)
    (descriptors : before.store.host.closureDescriptors = tables.descriptors)
    (calleeLabelValid : AllLabels calleeLabels)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before)
    (sourceStartLe : sourceStart ≤ n)
    (targetStartLe : targetStart ≤ time) :
    Nonempty (CacheReturn s view rel ty saved entry input oracle
      (returnMachine cache trap target.wasmModule hosts.env) start sourceStart targetStart) := by
  obtain ⟨sc',body,compiled,program,calleeLs,map,code,compiledReturn,emittedReturn,targetCode,
    emptyStack,mapExt,heap,charge,⟨image⟩⟩ := current.code
  rw [returnControl] at code
  cases code
  obtain ⟨concrete,localRead,valueRel⟩ := image.reads trivial getValue
  have payload := CachePayload.ofBinding valueRel typed abi used
  obtain ⟨result, readResult, retStateEq⟩ :=
    return_source returnControl kept returnStep
  have resultEq : result = value := by
    exact Except.ok.inj (readResult.symm.trans getValue)
  subst result
  have sourceReturned :
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.ret value, .cache name :: .bind sc d.fvarId ty tail :: saved,
          retState.rt⟩ := by
    have atNext := advanceSourceAt sourceAt returnStep
    rw [retStateEq] at atNext
    rw [sourceFrames] at atNext
    simpa [retStateEq] using atNext
  have returnCode : compiled = [.localGet resultVar, .ret] :=
    return_compiled compiledReturn
  have emitted : instructions source calleeFn calleeLabelCtx
      [.localGet resultVar, .ret] = .ok program := by
    simpa [returnCode] using emittedReturn
  obtain ⟨retIndex, retSlot, load⟩ := image.physical localRead
  have programEq : program = [.localGet retIndex, .ret] :=
    return_adapted emitted retSlot
  let targetFrames := calleeLabels ++
    StructuredWasmFrame.call 1 s.ls.values s.ls s.continuation :: s.guardLabel :: frames
  have targetFramesEq : before.frames = targetFrames := current.saved
  have atReturn : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨before.store, .running calleeLs
        (.localGet retIndex :: .ret :: calleeOuter), targetFrames⟩ := by
    rw [reached]
    congr 1
    cases before with
    | mk oldStore oldControl oldFrames =>
        simp only at targetCode targetFramesEq
        cases targetCode
        cases targetFramesEq
        simp [programEq]
  have getStep : Wasm.execOne 1 target.wasmModule before.store calleeLs
      (.localGet retIndex) hosts.env =
      .Fallthrough before.store
        {calleeLs with values := [physicalOfLane concrete.toLaneValue]} := by
    simp only [Wasm.execOne.eq_def, load, emptyStack]
  have atReturning : atTime
      (returnMachine cache trap target.wasmModule hosts.env) start (time + 2) =
      .inr ⟨before.store, .returning [physicalOfLane concrete.toLaneValue], targetFrames⟩ := by
    rw [atTime_succ, atTime_succ, atReturn]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, getStep]
  have callerResumed := nullary_return_to_caller
      (am := map) (cache := cache) (trap := trap)
      (wasm := target.wasmModule) (env := hosts.env)
      (initial := start) (time := time + 2) (store := before.store)
      (c := concrete) (v := value) (resultTy := ty)
      (calleeLabels := calleeLabels) (callerRemainder := s.ls.values)
      (callerLs := s.ls) (rest := s.continuation) (frames := s.guardLabel :: frames)
      calleeLabelValid (AddrMap.Extends.refl map) valueRel typed atReturning
  have retRuntime : retState.rt = calleeState.rt := by
    calc
      retState.rt = ({calleeState with control := .ret value}).rt :=
        congrArg (fun state : Spec.State .bits32 => state.rt) retStateEq
      _ = calleeState.rt := rfl
  refine ⟨{
    sourceTime := n + 1
    time := time + calleeLabels.length + 3
    runtime := retState.rt
    store := before.store
    am := map
    value := value
    concrete := concrete
    persisted := persisted
    sourceLater := by omega
    later := by omega
    sourceAt := sourceReturned
    targetAt := ?_
    ext := mapExt
    heap := ?_
    charge := ?_
    trace := ?_
    world := ?_
    payload := payload
    typed := typed
    persist := by rw [retRuntime]; exact persist
    cold := cold
    descriptors := descriptors
  }⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using callerResumed.1
  · rw [retRuntime]
    exact heap
  · rw [retRuntime]
    exact charge
  · rw [retRuntime]
    exact current.trace
  · rw [retRuntime]
    exact current.world

end FirTalos.HostedSteps
