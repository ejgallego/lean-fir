import Batteries.Tactic.OpenPrivate
import FirTalos.HostedClosureBind
import FirTalos.HostedDirectCall
import FirTalos.HostedClosureUnder
import FirTalos.HostedReturn

/-!
# Return from a saturated closure to its original caller

At the callee's source `.return`, invert its compiled code image to identify
the emitted local load and return. Run those instructions, pop the direct-call
frame, unwind the selected closure labels, reload the caller's result local,
and re-enter the saved source continuation.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open scoped Fir.LeanIR.Spec.RC
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private return_compiled return_adapted return_source from FirTalos.HostedReturn
open private unwind_under_labels reload_result_local from FirTalos.HostedClosureUnder
open private reenter from FirTalos.HostedContinuation

private theorem specValueRel_concrete_unique {m : AddrMap} {left right : ConcreteValue}
    {value : Spec.Value .bits32} (leftRel : SpecValueRel m left value)
    (rightRel : SpecValueRel m right value) : left = right := by
  cases leftRel <;> cases rightRel <;> simp_all [Word32.encodeImmediate]

variable {mod : Spec.Module} {table : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {labels : LabelContext}
  {outer : Wasm.Program} {frames : List StructuredWasmFrame}
  {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {x : FVarId}
  {raw : Array Spec.Arg} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {pending : Spec.State .bits32}
  {siteBefore : StructuredWasmState Host}
  {site : ClosureSite table seed ctx source fn labels [] outer frames
    sc d tail x raw rt saved pending siteBefore}
  {policy : Spec.ExclusivityPolicy .bits32} {oracle : Spec.ExternalOracle .bits32}
  {E : Type} {view : Array ConcreteExternalEvent → Array E}
  {event : E → Observed → Prop}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time : Nat}

/-- Return from any callee code image to the caller saved by a saturated
closure application. Callee labels and loaded caller operands are arbitrary.
The callee image is seeded at the caller's map, so any heap growth extends the
saved map and carries through the returned value and caller locals.
-/
theorem CodeImage.advanceClosureReturn
    {before : StructuredWasmState Host}
    {depth : Nat} {operands : List Wasm.Value}
    {calleeCtx : Fir.Wasm.Context} {calleeSource : Fir.Wasm.Function}
    {calleeLabelCtx : LabelContext} {calleeOuter : Wasm.Program}
    {calleeLabels : List StructuredWasmFrame}
    {calleeState : Spec.State .bits32}
    {calleeScope : Spec.Scope .bits32} {resultVar : FVarId}
    {retState : Spec.State .bits32}
    (current : CodeImage mod table site.am calleeCtx source calleeSource calleeLabelCtx []
      calleeOuter
      (calleeLabels ++
        (.call 1 [] {site.ls with values := operands} [.localSet site.dest] ::
          site.branchFrames depth))
      view event calleeState before)
    (returnControl : calleeState.control = .code calleeScope (.return resultVar))
    (sourceFrames : calleeState.frames =
      .bind sc d.fvarId site.ty tail :: saved)
    (kept : KeepsResult calleeScope)
    (returnStep : Spec.step mod policy oracle calleeState = .inr retState)
    (bindPreserves : ∀ value, calleeScope.get resultVar = .ok value →
      Spec.checkedValue value site.ty = .ok value)
    (calleeLabelValid : AllLabels calleeLabels)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start time = .inr before)
    (getAtomic : hostedAtomic (.localGet site.dest) = true)
    (setAtomic : hostedAtomic (.localSet site.dest) = true) :
    ∃ value, ∃ sourceAfter : Spec.State .bits32,
      ∃ finalAfter : StructuredWasmState Host,
      calleeScope.get resultVar = .ok value ∧
      Spec.step mod policy oracle calleeState = .inr retState ∧
      Spec.step mod policy oracle retState = .inr sourceAfter ∧
      sourceAfter.control = .code (Spec.boundScope sc d.fvarId value) tail ∧
      sourceAfter.frames = saved ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
        (time + calleeLabels.length + 4 + depth + 1 + 2) = .inr finalAfter ∧
      CodeImage mod table seed ctx source fn labels [] outer frames view event
        sourceAfter finalAfter := by
  obtain ⟨trace, world, savedTarget, calleeSc, body, compiled, program, calleeLs,
      map, sourceCode, compiledEq, emitted, targetCode, stackEq, mapExt, heap, charge,
      ⟨calleeImage⟩⟩ := current
  have sourceBodyEq : body = .return resultVar := by
    have eq : Fir.LeanIR.Spec.Control.code calleeSc body =
        Fir.LeanIR.Spec.Control.code calleeScope (.return resultVar) :=
      sourceCode.symm.trans returnControl
    cases eq
    rfl
  have sourceScopeEq : calleeSc = calleeScope := by
    have eq : Fir.LeanIR.Spec.Control.code calleeSc body =
        Fir.LeanIR.Spec.Control.code calleeScope (.return resultVar) :=
      sourceCode.symm.trans returnControl
    cases eq
    rfl
  subst calleeSc
  subst body
  obtain ⟨value, getValue, retStateEq⟩ :=
    return_source (mod := mod) (policy := policy) (oracle := oracle)
      (st := calleeState) (next := retState) returnControl kept returnStep
  have retControl : retState.control = .ret value := by
    simp only [retStateEq]
  have retFrames : retState.frames = .bind sc d.fvarId site.ty tail :: saved := by
    rw [retStateEq, sourceFrames]
  have checkedValue := bindPreserves value getValue
  let sourceAfter : Spec.State .bits32 :=
    ⟨.code (Spec.boundScope sc d.fvarId value) tail, saved, retState.rt⟩
  have bindStep : Spec.step mod policy oracle retState = .inr sourceAfter := by
    simp [Spec.step, Spec.advance, retControl, retFrames, Spec.continueLet,
      checkedValue, sourceAfter, Spec.boundScope, Bind.bind, Except.bind, pure, Except.pure]
  have compileReturn : compiled = [.localGet resultVar, .ret] := by
    exact return_compiled (ctx := calleeCtx) compiledEq
  have emittedReturn : instructions source calleeSource calleeLabelCtx
      [.localGet resultVar, .ret] = .ok program := by
    simpa [compileReturn] using emitted
  obtain ⟨concrete, localValue, valueRelated⟩ := calleeImage.reads trivial getValue
  obtain ⟨retIndex, retSlot, retPhysical⟩ := calleeImage.physical localValue
  have programEq : program = [.localGet retIndex, .ret] :=
    return_adapted emittedReturn retSlot
  have calleeEmpty : calleeLs.values = [] := by simpa using stackEq
  have beforeShape : before =
      ⟨before.store, .running calleeLs
        (.localGet retIndex :: .ret :: calleeOuter),
        calleeLabels ++
          (.call 1 [] {site.ls with values := operands} [.localSet site.dest] ::
            site.branchFrames depth)⟩ := by
    cases before with
    | mk store control targetFrames =>
      simp only [StructuredWasmState.mk.injEq]
      constructor
      · trivial
      constructor
      · calc
          control = .running calleeLs (program ++ calleeOuter) := targetCode
          _ = .running calleeLs (.localGet retIndex :: .ret :: calleeOuter) := by
            rw [programEq]
            rfl
      · exact savedTarget
  have atReturn : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨before.store, .running calleeLs
        (.localGet retIndex :: .ret :: calleeOuter),
        calleeLabels ++
          (.call 1 [] {site.ls with values := operands} [.localSet site.dest] ::
            site.branchFrames depth)⟩ := by
    rw [reached]
    exact congrArg Sum.inr beforeShape
  have callerLocalsImage : LocalImage site.am sc (fun _ => True) fn
      {site.ls with values := operands} := by
    refine ⟨site.image.locals, ?_, site.image.reads, ?_⟩
    · simpa using site.image.shape
    · intro y concreteValue localValue'
      obtain ⟨index, found, physical⟩ := site.image.physical localValue'
      exact ⟨index, found, by simpa [Wasm.Locals.get] using physical⟩
  obtain ⟨out, ⟨outImage⟩, outEmpty, afterCall⟩ :=
    directCall_return_frame (cache := cache) (trap := trap)
      (wm := target.wasmModule) (env := hosts.env) (initial := start)
      (time := time) (store := before.store) (calleeLs := calleeLs)
      (callerLs := {site.ls with values := operands}) (retIdx := retIndex)
      (yIdx := site.dest) (c := concrete) (v := value) (amSaved := site.am) (am := map)
      (callerSc := sc) (y := d.fvarId) (callerFn := fn)
      (calleeOuter := calleeOuter) (callerRest := [])
      (calleeLabels := calleeLabels) (restFrames := site.branchFrames depth)
      calleeLabelValid atReturn retPhysical calleeEmpty mapExt valueRelated
      site.resultSlot callerLocalsImage
  have boundRead : (Spec.boundScope sc d.fvarId value).get d.fvarId = .ok value := by
    simp [Spec.boundScope, Spec.Scope.get, Spec.need]
  obtain ⟨boundConcrete, assigned, boundRelated⟩ := outImage.reads trivial boundRead
  obtain ⟨destIndex, destSlot, destPhysical⟩ := outImage.physical assigned
  have destIndexEq : destIndex = site.dest :=
    Option.some.inj (destSlot.symm.trans site.resultSlot)
  have sameConcrete : boundConcrete = concrete := specValueRel_concrete_unique
    boundRelated valueRelated
  have destPhysical' : out.get site.dest = some (physicalOfLane concrete.toLaneValue) := by
    rw [← destIndexEq, destPhysical, sameConcrete]
  let afterLabels : StructuredWasmState Host :=
    ⟨before.store, .running out (.localGet site.dest :: .localSet site.dest ::
      (site.last ++ outer)), frames⟩
  have labelsUnwound := unwind_under_labels hostedAtomic
    (fun store => store.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
    (store := before.store) (locals := out) (base := []) (rest :=
      .localGet site.dest :: .localSet site.dest :: (site.last ++ outer))
    (frames := frames) (start := start)
    (time := time + calleeLabels.length + 4) (depth := depth)
    outEmpty (by
      simpa [afterLabels, ClosureSite.branchFrames, List.append_assoc,
        List.singleton_append] using afterCall)
  let afterReload : StructuredWasmState Host :=
    ⟨before.store, .running out (site.last ++ outer), frames⟩
  have reloaded := reload_result_local hostedAtomic
    (fun store => store.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
    (index := site.dest) (getAtomic := getAtomic) (setAtomic := setAtomic)
    (start := start) (time := time + calleeLabels.length + 4 + depth + 1)
    (store := before.store) (locals := out) (value := physicalOfLane concrete.toLaneValue)
    (tail := []) (rest := site.last ++ outer) (frames := frames)
    destPhysical' outEmpty
    (by simpa [afterLabels] using labelsUnwound)
  have finalAfterEq :
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
        (time + calleeLabels.length + 4 + depth + 1 + 2) = .inr afterReload := by
    simpa [afterReload, Nat.add_assoc] using reloaded
  let sourceCallerBase : Spec.State .bits32 :=
    ⟨.code sc (.let d tail), saved, retState.rt⟩
  have mapSeed : seed.Extends map := site.extendsSeed.trans mapExt
  have traceFinal : TraceRel event (view before.store.host.runtime.trace)
      (publicObservedTrace mod sourceCallerBase.rt.trace) := by
    simpa [sourceCallerBase, retStateEq] using trace
  have worldFinal : before.store.host.runtime.world = sourceCallerBase.rt.world := by
    simpa [sourceCallerBase, retStateEq] using world
  have heapAfter : HeapRel table sourceAfter.rt.heap
      afterReload.store.host.runtime.heap map := by
    simpa [sourceAfter, afterReload, retStateEq] using heap
  have outputImage : LocalImage map (Spec.boundScope sc d.fvarId value)
      (fun y => y = d.fvarId ∨ True) fn out := by
    refine ⟨outImage.locals, outImage.shape, ?_, outImage.physical⟩
    intro y v member read
    exact outImage.reads trivial read
  have binding : BindingAfter table sourceCallerBase sc d.fvarId tail map
      (fun _ => True) fn before.store site.ls (site.last ++ outer) frames
      sourceAfter afterReload := by
    refine ⟨value, out, map, ?_, ?_, ?_, ?_, .inl rfl, AddrMap.Extends.refl _,
      heapAfter, ?_, ⟨outputImage⟩⟩
    · rfl
    · rfl
    · rfl
    · exact outEmpty.trans site.stackEq.symm
    · simpa [sourceAfter, afterReload, retStateEq] using charge
  have image := reenter (tables := table) (seed := seed) (mod := mod)
    (ctx := ctx) (source := source) (fn := fn) (labels := labels) (stack := [])
    (outer := outer) (frames := frames) (view := view) (event := event)
    (st := sourceCallerBase) (initial := before.store) (ls := site.ls)
    (next := sourceAfter) (after := afterReload) traceFinal worldFinal
    site.continuation site.adapted site.stackEq mapSeed binding
  exact ⟨value, sourceAfter, afterReload, getValue, returnStep,
    bindStep, rfl, rfl, finalAfterEq, image⟩

end FirTalos.HostedSteps
