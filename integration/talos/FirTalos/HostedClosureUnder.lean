import FirTalos.HostedClosureArguments
import Fir.Compiler.HeapConstructors
import Batteries.Tactic.OpenPrivate
import FirTalos.HostedClosureFields
import FirTalos.HostedClosureCreate
import FirTalos.HostedOperands
import FirTalos.HostedTrace

/-!
# Underapplied closure argument loads

A successful nonempty closure application compiles its new arguments with
`compileArgs` before the target-specific candidate branch. This module turns
the `ReadsLocals` evidence into word32 loads for the hosted instruction
segment.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedOperands FirTalos.HostedTrace

private theorem unwind_under_labels {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    {start : StructuredWasmState σ} {time depth : Nat}
    {store : Wasm.Store σ} {locals : Wasm.Locals} {base : List Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (values : locals.values = base)
    (atStart : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start time = .inr ⟨store, .running locals [],
        List.replicate depth (.label 0 base []) ++
          [.label 0 base rest] ++ frames⟩) :
    atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start (time + depth + 1) = .inr ⟨store, .running locals rest, frames⟩ := by
  have localsEq : {locals with values := base} = locals := by
    cases locals with
    | mk params locs vals => simp_all
  induction depth generalizing time with
  | zero =>
      rw [show time + 0 + 1 = time + 1 by omega, atTime_succ, atStart]
      simp [targetStepWithTerminal, values, localsEq]
  | succ depth ih =>
      have one :
          (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
              time ⟨store, .running locals [],
                List.replicate (depth + 1) (.label 0 base []) ++
                  [.label 0 base rest] ++ frames⟩ =
            .inr ⟨store, .running locals [],
              List.replicate depth (.label 0 base []) ++
                [.label 0 base rest] ++ frames⟩ := by
        simp [targetStepWithTerminal, values, localsEq, List.replicate_succ,
          List.append_assoc]
      have atNext : atTime
          (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
          start (time + 1) = .inr ⟨store, .running locals [],
            List.replicate depth (.label 0 base []) ++ [.label 0 base rest] ++ frames⟩ := by
        rw [atTime_succ, atStart]
        exact one
      have done := ih (time := time + 1) atNext
      simpa only [Nat.add_assoc, Nat.add_comm 1 depth, Nat.add_left_comm] using done

private theorem reload_result_local {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    {index : Nat}
    (getAtomic : isAtomic (.localGet index) = true)
    (setAtomic : isAtomic (.localSet index) = true)
    {start : StructuredWasmState σ} {time : Nat}
    {store : Wasm.Store σ} {locals : Wasm.Locals}
    {value : Wasm.Value} {tail : List Wasm.Value} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (found : locals.get index = some value)
    (values : locals.values = tail)
    (atStart : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start time = .inr ⟨store, .running locals
        (.localGet index :: .localSet index :: rest), frames⟩) :
    atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start (time + 2) = .inr ⟨store, .running locals rest, frames⟩ := by
  let pushed := {locals with values := value :: tail}
  have list_set_same {α : Type} (xs : List α) (i : Nat) (v : α)
      (found : xs[i]? = some v) : xs.set i v = xs := by
    induction xs generalizing i with
    | nil => simp at found
    | cons head xs ih =>
      cases i with
      | zero => simp at found; subst v; rfl
      | succ i =>
        have tailFound : xs[i]? = some v := by simpa using found
        rw [List.set_cons_succ, ih i tailFound]
  have getStep :
      targetStepWithTerminal isAtomic trace terminal classify mod env time
        ⟨store, .running locals (.localGet index :: .localSet index :: rest), frames⟩ =
      .inr ⟨store, .running pushed (.localSet index :: rest), frames⟩ := by
    have exec : Wasm.execOne 1 mod store locals (.localGet index) env =
        .Fallthrough store pushed := by
      simp only [Wasm.execOne.eq_def, found, values]
      rfl
    simp [targetStepWithTerminal, getAtomic, exec, pushed]
  have setStep :
      targetStepWithTerminal isAtomic trace terminal classify mod env (time + 1)
        ⟨store, .running pushed (.localSet index :: rest), frames⟩ =
      .inr ⟨store, .running locals rest, frames⟩ := by
    have baseSet : locals.set? index value = some locals := by
      unfold Wasm.Locals.set?
      by_cases h : index < locals.params.length
      · have foundParams : locals.params[index]? = some value := by
          simpa [Wasm.Locals.get, h] using found
        have paramsSame := list_set_same locals.params index value foundParams
        simp [h, paramsSame]
      · by_cases h' : index < locals.params.length + locals.locals.length
        · have foundLocals : locals.locals[index - locals.params.length]? = some value := by
            simpa [Wasm.Locals.get, h, h'] using found
          have localsSame := list_set_same locals.locals (index - locals.params.length)
            value foundLocals
          simp [h, h', localsSame]
        · simp [Wasm.Locals.get, h, h'] at found
    have stackSet :
        ({locals with values := value :: tail}.set? index value) =
          some {locals with values := value :: tail} := by
      unfold Wasm.Locals.set?
      by_cases h : index < locals.params.length
      · have foundParams : locals.params[index]? = some value := by
          simpa [Wasm.Locals.get, h] using found
        have paramsSame := list_set_same locals.params index value foundParams
        simp [h, paramsSame]
      · by_cases h' : index < locals.params.length + locals.locals.length
        · have foundLocals : locals.locals[index - locals.params.length]? = some value := by
            simpa [Wasm.Locals.get, h, h'] using found
          have localsSame := list_set_same locals.locals (index - locals.params.length)
            value foundLocals
          simp [h, h', localsSame]
        · simp [Wasm.Locals.get, h, h'] at found
    have exec : Wasm.execOne 1 mod store pushed (.localSet index) env =
        .Fallthrough store locals := by
      have executed : Wasm.execOne 1 mod store
          {locals with values := value :: tail} (.localSet index) env =
            .Fallthrough store {locals with values := tail} := by
        simp only [Wasm.execOne.eq_def, stackSet]
      have popped : {locals with values := tail} = locals := by
        cases locals with
        | mk params locs vals => simp_all
      simpa [pushed, popped] using executed
    simp [targetStepWithTerminal, setAtomic, exec]
  have afterGet : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start (time + 1) = .inr ⟨store, .running pushed (.localSet index :: rest), frames⟩ := by
    rw [atTime_succ, atStart]
    exact getStep
  have afterSet : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      start ((time + 1) + 1) = .inr ⟨store, .running locals rest, frames⟩ := by
    rw [atTime_succ, afterGet]
    exact setStep
  simpa [Nat.add_assoc] using afterSet

/-- Execute the emitted argument prefix after an arbitrary preceding capture
stack. The lane relation is exactly the precondition of
`HostedOperands.load_segment`, and the resulting reachability is valid at any
absolute machine time. -/
theorem closureApplyArgumentLoad_segment {σ E R : Type}
    {m : AddrMap} {ctx : Fir.Wasm.Context}
    {raw : Array Spec.Arg} {code : List Fir.Wasm.Instruction}
    {kinds : Array AbiKind} {sc : Spec.Scope .bits32}
    {locals : FVarId → Option ConcreteValue} {xs : Array (Spec.Value .bits32)}
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {localsTarget : Wasm.Locals} {program : Wasm.Program}
    (compiled : compileArgs ctx raw = .ok (code, kinds))
    (read : ReadsLocals m sc locals raw)
    (mapped : raw.mapM sc.arg = .ok xs)
    (objects : ∀ v ∈ xs, v.matchesType .tobject = true)
    (emitted : FirTalos.instructions source fn labels code = .ok program)
    (isAtomic : Wasm.Instruction → Bool)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ) (store : Wasm.Store σ)
    (mapping : Word32LocalMap locals (fn.params.toList ++ fn.locals.toList) localsTarget)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    ∃ fields : List Word32,
      fields = (xs.map (wordOf m)).toList ∧
      code = (raw.map operand).toList ∧
      fields.length = raw.size ∧
      TraceRel (SpecValueRel m) (fields.map ConcreteValue.word32).toArray xs ∧
      FinitePath (StructuredWasmStep mod env) code.length
        ⟨store, .running localsTarget (program ++ rest), frames⟩
        ⟨store, .running {localsTarget with
          values := (fields.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++
            localsTarget.values} rest, frames⟩ ∧
      ∀ start time,
        atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
          start time = .inr ⟨store, .running localsTarget (program ++ rest), frames⟩ →
        atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
          start (time + code.length) = .inr ⟨store, .running {localsTarget with
            values := (fields.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++
              localsTarget.values} rest, frames⟩ := by
  obtain ⟨fields, fieldsEq, codeEq, count, loads, values⟩ := closureApplyArgumentWords
    compiled read mapped objects
  have executed := HostedOperands.load_segment isAtomic trace terminal classify
    (source := source) (fn := fn) (labels := labels) (locals := locals)
    (fields := fields) (loads := loads) emitted constAtomic getAtomic mod env store localsTarget mapping rest frames
  exact ⟨fields, fieldsEq, codeEq, count, values, executed.1, executed.2⟩

private def closureLaneWord : LaneValue → Word32
  | .word32 word => word
  | _ => .zero

private theorem decodeClosureWords (index : Nat) (kinds : List AbiKind) (words : List Word32)
    (sameSize : kinds.length = words.length)
    (objectFields : ∀ kind ∈ kinds, kind.isObjectField = true) :
    decodePhysicalLanes index kinds (fieldValues words) =
      .ok (words.map LaneValue.word32) := by
  induction kinds generalizing index words with
  | nil =>
      cases words with
      | nil => rfl
      | cons word words => simp at sameSize
  | cons kind kinds ih =>
      cases words with
      | nil => simp at sameSize
      | cons word words =>
          have kindField := objectFields kind (by simp)
          have kindI32 : kind.valueType = .i32 := by
            cases kind <;> simp_all [AbiKind.isObjectField, AbiKind.valueType]
          have tailSize : kinds.length = words.length := by simp at sameSize; omega
          have tailDecoded := ih (index + 1) words tailSize (by
            intro next member
            exact objectFields next (by simp [member]))
          change decodePhysicalLanes index (kind :: kinds)
            (.i32 (UInt32.ofNat word.value) :: fieldValues words) =
              .ok (List.map LaneValue.word32 (word :: words))
          simp only [decodePhysicalLanes]
          have head : decodePhysicalLane kind (.i32 (UInt32.ofNat word.value)) =
              .ok (.word32 word) := by
            simp [decodePhysicalLane, kindI32, Word32.ofUInt32_ofNat_value]
          have tailDecoded' : decodePhysicalLanes (index + 1) kinds
              (fieldValues words) = .ok (List.map LaneValue.word32 words) := tailDecoded
          rw [head, tailDecoded']
          rfl

private def closureCaptureWords (lanes : Array LaneValue) : List Word32 :=
  lanes.toList.map closureLaneWord

private def closurePartialWords (m : AddrMap) (lanes : Array LaneValue)
    (arguments : Array (Spec.Value .bits32)) : List Word32 :=
  closureCaptureWords lanes ++ (arguments.map (wordOf m)).toList

def closurePartialLanes (m : AddrMap) (lanes : Array LaneValue)
    (arguments : Array (Spec.Value .bits32)) : Array LaneValue :=
  (closurePartialWords m lanes arguments).map LaneValue.word32 |>.toArray

private def closurePartialPhysical (m : AddrMap) (lanes : Array LaneValue)
    (arguments : Array (Spec.Value .bits32)) : List Wasm.Value :=
  fieldValues (closurePartialWords m lanes arguments)

/-- Captures contain only word32 lanes, so partialApply's new array is the
original closure snapshot followed by the source arguments' canonical words. -/
theorem closurePartialLanes_eq_append
    {m : AddrMap} {kinds : Array AbiKind} {xs : Array (Spec.Value .bits32)}
    {lanes : Array LaneValue} (captures : Captures m kinds xs lanes)
    (arguments : Array (Spec.Value .bits32)) :
    closurePartialLanes m lanes arguments =
      lanes ++ (arguments.map fun value => LaneValue.word32 (wordOf m value)) := by
  have wordAt : ∀ i, i < lanes.size → ∃ word, lanes[i]? = some (.word32 word) := by
    intro i hi
    have hiXs : i < xs.size := by rw [← captures.size]; exact hi
    have hiKinds : i < kinds.size := by rw [captures.count]; exact hiXs
    have kindAt : kinds[i]? = some kinds[i] := by
      exact Array.getElem?_eq_getElem hiKinds
    have valueAt : xs[i]? = some xs[i] := by
      exact Array.getElem?_eq_getElem hiXs
    obtain ⟨_, ⟨word, atLane, _⟩⟩ := captures.slot i kinds[i] xs[i] kindAt valueAt
    exact ⟨word, atLane⟩
  have rebuilt : (lanes.toList.map fun lane => LaneValue.word32 (closureLaneWord lane)).toArray =
      lanes := by
    apply Array.ext
    · simp
    · intro i hiLeft hiRight
      obtain ⟨word, atLane⟩ := wordAt i hiRight
      have laneEq : lanes[i] = .word32 word := by
        rw [Array.getElem?_eq_getElem hiRight] at atLane
        exact Option.some.inj atLane
      simp [closureLaneWord, laneEq]
  have captureListEq :
      (lanes.toList.map fun lane => LaneValue.word32 (closureLaneWord lane)) = lanes.toList := by
    apply List.toArray_inj
    simpa using rebuilt
  have captureListEq' :
      List.map (LaneValue.word32 ∘ closureLaneWord) lanes.toList = lanes.toList := by
    simpa [Function.comp_def] using captureListEq
  simp [closurePartialLanes, closurePartialWords, closureCaptureWords,
    List.map_append, List.map_map, captureListEq']

/-- The selected underapplication branch executes its projected capture
loads, source compileArgs loads, and the actual partialApply import. It then
unwinds the candidate labels and performs the dispatch result reload and the
enclosing let localSet. -/
theorem closureUnderCandidate_body_segment
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {m : AddrMap} {ctx : Fir.Wasm.Context} {decl : LCNF.Decl .impure}
    {raw : Array Spec.Arg} {argumentCode : List Fir.Wasm.Instruction}
    {argumentKinds paramKinds captureKinds fieldKinds : Array AbiKind}
    {sc : Spec.Scope .bits32} {locals : FVarId → Option ConcreteValue}
    {arguments captureValues : Array (Spec.Value .bits32)}
    {captureLanes : Array LaneValue} {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {labels : LabelContext} {target : AdaptedModule}
    {spell : Name → String}
    {hosts : FirTalos.Concrete.ResolvedHosts} {arity fixed : Nat}
    {resultKind : AbiKind} {declId closureId : FVarId}
    {closureIndex resultIndex : Nat} {closureAddress newAddress : Word32} {mem : MemoryState}
    {localsTarget : Wasm.Locals} {captureProgram argumentProgram partialProgram : Wasm.Program}
    {store : Wasm.Store Host} {base : List Wasm.Value}
    {outer : Wasm.Program} {frames : List StructuredWasmFrame}
    {start : StructuredWasmState Host} {time depth : Nat}
    (compiledArgs : compileArgs ctx raw = .ok (argumentCode, argumentKinds))
    (readArgs : ReadsLocals m sc locals raw)
    (mappedArgs : raw.mapM sc.arg = .ok arguments)
    (argumentsObjects : ∀ v ∈ arguments, v.matchesType .tobject = true)
    (argumentsEmitted : FirTalos.instructions source fn labels argumentCode = .ok argumentProgram)
    (capture : Captures m captureKinds captureValues captureLanes)
    (projectionKinds : ProjectionKinds captureKinds paramKinds)
    (snapshot : store.host.closureApplication? =
      some ⟨closureAddress, decl.name, arity, captureKinds, captureLanes⟩)
    (failureClear : store.host.failure? = none)
    (closureFound : findFVar? (fn.params.toList ++ fn.locals.toList) closureId =
      some closureIndex)
    (closureLoad : localsTarget.get closureIndex =
      some (.i32 (UInt32.ofNat closureAddress.value)))
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (captureEmitted : FirTalos.instructions source fn labels
      (compileFixedClosureFields closureId decl arity captureValues.size paramKinds) =
        .ok captureProgram)
    (partialEmitted : FirTalos.instructions source fn labels
      [.call (.runtime (.partialApply decl.name arity fixed fieldKinds resultKind)),
        .localSet declId] = .ok partialProgram)
    (dispatch : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (fixedEq : fixed = fieldKinds.size)
    (fieldCount : captureValues.size + arguments.size = fieldKinds.size)
    (fieldObjects : ∀ kind ∈ fieldKinds.toList, kind.isObjectField = true)
    (allocated : allocateClosure store.host.runtime.heap source.closureDispatch
      source.closureDescriptors decl.name arity fieldKinds
      (closurePartialLanes m captureLanes arguments) = .ok (mem, newAddress))
    (shape : fn.params.size + fn.locals.size =
      localsTarget.params.length + localsTarget.locals.length)
    (mapping : Word32LocalMap locals (fn.params.toList ++ fn.locals.toList) localsTarget)
    (constAtomic : ∀ value, hostedAtomic (.const value) = true)
    (getAtomic : ∀ index, hostedAtomic (.localGet index) = true)
    (setAtomic : ∀ index, hostedAtomic (.localSet index) = true)
    (resultFound : findFVar? (fn.params.toList ++ fn.locals.toList) declId =
      some resultIndex)
    (localsAtStart : localsTarget.values = base)
    (atStart : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running localsTarget
        (captureProgram ++ argumentProgram ++ partialProgram),
        List.replicate depth (.label 0 base []) ++
          [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames⟩) :
    ∃ out captureWords argumentWords,
      captureWords = closureCaptureWords captureLanes ∧
      argumentWords = (arguments.map (wordOf m)).toList ∧
      TraceRel (SpecValueRel m)
        (captureWords.map ConcreteValue.word32).toArray captureValues ∧
      TraceRel (SpecValueRel m)
        (argumentWords.map ConcreteValue.word32).toArray arguments ∧
      LocalUpdate localsTarget out resultIndex (.i32 (UInt32.ofNat newAddress.value)) ∧
      out.params.length = localsTarget.params.length ∧
      out.locals.length = localsTarget.locals.length ∧
      out.values = base ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
        (time + 2 * captureValues.size + argumentCode.length + 2 + depth + 1 + 2) =
        .inr ⟨replaceHeap store mem, .running out outer, frames⟩ := by
  obtain ⟨captureWords, captureLanesEq, captureRelated, afterCapture⟩ :=
    projectClosureFields capture projectionKinds snapshot failureClear closureFound closureLoad
      adapted resolved captureEmitted
      (rest := argumentProgram ++ partialProgram)
      (by simpa [List.append_assoc] using atStart)
  let afterCaptureLocals := {localsTarget with values :=
    (fieldValues captureWords).reverse ++ localsTarget.values}
  have argumentRun := closureApplyArgumentLoad_segment compiledArgs readArgs mappedArgs
    argumentsObjects argumentsEmitted hostedAtomic constAtomic getAtomic
    (fun current => current.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env store
    (localsTarget := afterCaptureLocals)
    (mapping := by
      intro x word found
      obtain ⟨index, lookup, targetValue⟩ := mapping found
      exact ⟨index, lookup, by
        simpa [afterCaptureLocals, Wasm.Locals.get] using targetValue⟩)
    (rest := partialProgram)
    (frames := List.replicate depth (.label 0 base []) ++
      [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames)
  obtain ⟨argumentWords, argumentWordsEq, argumentCodeEq, argumentCount,
      argumentRelated, _, argumentAt⟩ := argumentRun
  have captureWordsEq : captureWords = closureCaptureWords captureLanes := by
    rw [captureLanesEq]
    simp [closureCaptureWords, closureLaneWord, List.map_map, Function.comp_def]
  have argumentWordsEq' : argumentWords =
      (arguments.map (wordOf m)).toList := argumentWordsEq
  have argWordsCount : argumentWords.length = arguments.size := by
    simpa using argumentRelated.1
  have sizeFields : (closurePartialWords m captureLanes arguments).length =
      fieldKinds.size := by
    simp [closurePartialWords, closureCaptureWords]
    rw [capture.size]
    exact fieldCount
  have decoded : decodePhysicalLanes 0 fieldKinds.toList
      (closurePartialPhysical m captureLanes arguments) =
      .ok (closurePartialLanes m captureLanes arguments).toList := by
    simpa [closurePartialPhysical, closurePartialLanes] using
      decodeClosureWords 0 fieldKinds.toList (closurePartialWords m captureLanes arguments)
        sizeFields.symm fieldObjects
  let afterCaptureLocalsBase := {localsTarget with values :=
    (fieldValues captureWords).reverse ++ base}
  let callLocals := {afterCaptureLocalsBase with values := base}
  have callLocalsShape : fn.params.size + fn.locals.size =
      callLocals.params.length + callLocals.locals.length := by
    simpa [callLocals, afterCaptureLocalsBase] using shape
  have afterArgumentsAt : atTime
      (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 2 * captureValues.size + argumentCode.length) =
      .inr ⟨store, .running
        {callLocals with values :=
          (closurePartialPhysical m captureLanes arguments).reverse ++ base}
        partialProgram,
        List.replicate depth (.label 0 base []) ++
          [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames⟩ := by
    have afterCaptureForArguments : atTime
        (fun n state => targetStepWithTerminal hostedAtomic
          (fun current => current.host.runtime.trace) (readReturn cache)
          (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env n state)
        start (time + 2 * captureValues.size) =
          .inr ⟨store, .running afterCaptureLocals (argumentProgram ++ partialProgram),
            List.replicate depth (.label 0 base []) ++
              [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames⟩ := by
      simpa [returnMachine, afterCaptureLocals, List.append_assoc] using afterCapture
    have rawAt := argumentAt start (time + 2 * captureValues.size) afterCaptureForArguments
    have stackEq :
        (argumentWords.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++
            afterCaptureLocals.values =
          (closurePartialPhysical m captureLanes arguments).reverse ++ base := by
      simp [closurePartialPhysical, closurePartialWords, fieldValues,
        argumentWordsEq', captureWordsEq, afterCaptureLocals, localsAtStart,
        List.reverse_append]
    simpa [returnMachine, callLocals, stackEq, List.append_assoc] using rawAt
  have partialRun := partialApply_call_set_segment
    (isAtomic := hostedAtomic) (observe := viewEvents id)
    (terminal := readReturn cache) (fallback := trap)
    (adapted := adapted) (resolved := resolved) (emitted := partialEmitted)
    (dispatch := dispatch) (descriptors := descriptors) (fixedEq := fixedEq)
    (rest := [])
    (frames := List.replicate depth (.label 0 base []) ++
      [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames)
    (count := by
      simpa [closurePartialPhysical, closurePartialWords, fieldValues] using sizeFields)
    (decoded := decoded) (allocated := allocated) (shape := callLocalsShape)
    (atomic := setAtomic)
  obtain ⟨index, out, setFound, update, pars, localsLen, stack, _path, runAt⟩ := partialRun
  have indexEq : index = resultIndex :=
    Option.some.inj (setFound.symm.trans resultFound)
  subst index
  let afterCall : StructuredWasmState Host :=
    ⟨replaceHeap store mem, .running out [],
      List.replicate depth (.label 0 base []) ++
        [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames⟩
  have afterCallAt : atTime
      (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 2 * captureValues.size + argumentCode.length + 2) = .inr afterCall := by
    have exactStart : atTime
        (returnMachine cache trap target.wasmModule hosts.env) start
        (time + 2 * captureValues.size + argumentCode.length) =
        .inr ⟨store, .running
          {callLocals with values :=
            (closurePartialPhysical m captureLanes arguments).reverse ++ base}
          partialProgram,
          List.replicate depth (.label 0 base []) ++
            [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames⟩ :=
      afterArgumentsAt
    have exactStartForHelper : atTime
        (targetStepWithTerminal hostedAtomic (fun s => viewEvents id s.host.runtime)
          (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
          target.wasmModule hosts.env) start
        (time + 2 * captureValues.size + argumentCode.length) =
        .inr ⟨store, .running
          {callLocals with values :=
            (closurePartialPhysical m captureLanes arguments).reverse ++ callLocals.values}
          partialProgram,
          List.replicate depth (.label 0 base []) ++
            [.label 0 base (.localGet resultIndex :: .localSet resultIndex :: outer)] ++ frames⟩ := by
      simpa [returnMachine, viewEvents, List.append_assoc] using exactStart
    simpa [returnMachine, viewEvents, afterCall, List.append_assoc] using
      runAt start (time + 2 * captureValues.size + argumentCode.length)
        (by simpa only [List.append_nil] using exactStartForHelper)
  have afterCallValues : out.values = base := by
    calc
      out.values = callLocals.values := stack
      _ = base := by simp [callLocals]
  have afterLabels := unwind_under_labels hostedAtomic
    (fun current => current.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
    (store := replaceHeap store mem) (start := start)
    (time := time + 2 * captureValues.size + argumentCode.length + 2)
    (depth := depth) (rest := .localGet resultIndex :: .localSet resultIndex :: outer)
    (frames := frames) afterCallValues (by
      simpa only [returnMachine, viewEvents, afterCall, List.append_assoc,
        List.singleton_append] using afterCallAt)
  have reload := reload_result_local hostedAtomic
    (fun current => current.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
    (index := resultIndex) (start := start)
    (time := time + 2 * captureValues.size + argumentCode.length + 2 + depth + 1)
    (store := replaceHeap store mem) (locals := out) (rest := outer) (frames := frames)
    (getAtomic := getAtomic resultIndex) (setAtomic := setAtomic resultIndex)
    (found := update.1) (values := afterCallValues)
    afterLabels
  refine ⟨out, captureWords, argumentWords, captureWordsEq, argumentWordsEq',
    captureRelated, argumentRelated, update, pars, localsLen, stack, ?_⟩
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using reload

end FirTalos.HostedSteps
