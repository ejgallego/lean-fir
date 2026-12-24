import FirTalos.HostedClosureFields
import FirTalos.HostedOperands

/-!
# Entering a saturated closure declaration

After the candidate matcher has selected a saturated declaration, the
generated body loads its captured fields and explicit arguments before the
ordinary declaration call.  This module follows that exact source body in
the hosted structured machine and exposes the resulting internal call frame.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace
open Fir.Compiler.Simulation

variable {spell : Name → String}

private theorem splitInstructionsAppend
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {left right : List Fir.Wasm.Instruction} {program : Wasm.Program}
    (emitted : instructions source fn labels (left ++ right) = .ok program) :
    ∃ leftProgram rightProgram,
      instructions source fn labels left = .ok leftProgram ∧
      instructions source fn labels right = .ok rightProgram ∧
      program = leftProgram ++ rightProgram := by
  rw [FirTalos.Correctness.instructions_append] at emitted
  cases leftRun : instructions source fn labels left with
  | error e =>
    simp only [leftRun, bind, Except.bind] at emitted
    cases emitted
  | ok leftProgram =>
    cases rightRun : instructions source fn labels right with
    | error e =>
      simp only [leftRun, rightRun, bind, Except.bind] at emitted
      cases emitted
    | ok rightProgram =>
      simp only [leftRun, rightRun, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at emitted
      exact ⟨leftProgram, rightProgram, rfl, rfl, emitted.symm⟩

private def wordValues (words : List Word32) : List Wasm.Value :=
  words.map fun word => .i32 (UInt32.ofNat word.value)

private def callCallerLocals (locals : Wasm.Locals)
    (captures arguments : List Word32) : Wasm.Locals :=
  {locals with values := (wordValues arguments).reverse ++
    (fieldValues captures).reverse ++ locals.values}

private theorem take_append_head {α : Type} (headValues suffix : List α) :
    (headValues ++ suffix).take headValues.length = headValues := by
  induction headValues with
  | nil => simp
  | cons head tail ih => simp [List.cons_append, ih]

private theorem drop_append_head {α : Type} (headValues suffix : List α) :
    (headValues ++ suffix).drop headValues.length = suffix := by
  induction headValues with
  | nil => simp
  | cons head tail ih => simp [List.cons_append, ih]

private theorem sourceRegularCall_code_step
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {name : Name} {args : Array (Spec.Value .bits32)} {decl : Spec.Decl}
    {env : Spec.Env .bits32} {result : ImpureType} {body : Spec.Code}
    (control : st.control = .call name args)
    (found : mod.program.findDecl? name = some decl)
    (regular : (mod.metaOf name).initClass = .regular)
    (nonempty : args.isEmpty = false)
    (bound : Spec.bindParams [] decl.params args = .ok env)
    (typed : ImpureType.ofExpr? decl.type = some result)
    (bodyEq : decl.value = .code body) :
    Spec.step mod policy oracle st =
      .inr {st with control := .code {env, result := some result} body} := by
  have invoke : Spec.invoke mod oracle st name args =
      .ok {st with control := .code {env, result := some result} body} := by
    simp [Spec.invoke, Spec.need, Spec.ensure, found, regular, nonempty,
      bound, typed, bodyEq, bind, Except.bind, pure, Except.pure]
  simp [Spec.step, Spec.advance, control, invoke]

/-- Run a selected saturated candidate through capture projection, explicit
argument loads, and the actual internal declaration call. The caller supplies
the production compiled body and the adapted function-table resolution; the
proof executes the generated instructions and records the callee entry frame.
The parameter-count equality rules out the underapplication and excess-arg
branches at this boundary. -/
theorem saturatedClosureCallEntry
    {m : AddrMap} {captureKinds params : Array AbiKind}
    {captures : Array (Spec.Value .bits32)} {lanes : Array LaneValue}
    {address : Word32} {arity : Nat} {decl : LCNF.Decl .impure}
    {closureId resultId : FVarId} {closureIndex : Nat} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {source : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {ls : Wasm.Locals} {store : Wasm.Store Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {start : StructuredWasmState Host} {time : Nat}
    {frames : List StructuredWasmFrame} {rest : Wasm.Program}
    {argumentLocals : FVarId → Option ConcreteValue}
    {argumentCode : List Fir.Wasm.Instruction} {argumentProgram : Wasm.Program}
    {argumentWords : List Word32}
    {semanticArguments : Array (Spec.Value .bits32)}
    {bodyProgram : Wasm.Program} {callIndex resultIndex : Nat}
    {callee : Wasm.Function}
    (caps : Captures m captureKinds captures lanes)
    (fit : ProjectionKinds captureKinds params)
    (snapshot : store.host.closureApplication? =
      some ⟨address, decl.name, arity, captureKinds, lanes⟩)
    (clean : store.host.failure? = none)
    (closureLookup : findFVar? (fn.params.toList ++ fn.locals.toList) closureId =
      some closureIndex)
    (closureLoad : ls.get closureIndex = some (.i32 (UInt32.ofNat address.value)))
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (argumentLoads : TraceRel (Loads argumentLocals) argumentCode.toArray
      (argumentWords.map ConcreteValue.word32).toArray)
    (argumentRelated : TraceRel (SpecValueRel m)
      (argumentWords.map ConcreteValue.word32).toArray semanticArguments)
    (argumentEmitted : instructions source fn labels argumentCode = .ok argumentProgram)
    (mapping : HostedOperands.Word32LocalMap argumentLocals
      (fn.params.toList ++ fn.locals.toList) ls)
    (bodyEmitted : instructions source fn labels
      (compileFixedClosureFields closureId decl arity captures.size params ++
        (argumentCode ++ [.call (.declaration decl.name), .localSet resultId])) =
      .ok bodyProgram)
    (resultLookup : findFVar? (fn.params.toList ++ fn.locals.toList) resultId =
      some resultIndex)
    (callFound : callIndex? source (.declaration decl.name) = some callIndex)
    (notImport : target.wasmModule.imports[callIndex]? = none)
    (calleeFound : target.wasmModule.funcs[callIndex - target.wasmModule.imports.length]? =
      some callee)
    (saturated : captures.size + semanticArguments.size = arity)
    (calleeArity : callee.numParams = arity)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start time = .inr ⟨store, .running ls (bodyProgram ++ rest), frames⟩) :
    ∃ fields : List Word32,
      lanes = (fields.map LaneValue.word32).toArray ∧
      TraceRel (SpecValueRel m) (fields.map ConcreteValue.word32).toArray captures ∧
      TraceRel (SpecValueRel m) (argumentWords.map ConcreteValue.word32).toArray
        semanticArguments ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
        (time + 2 * captures.size + argumentCode.length + 1) =
        .inr ⟨store,
          .running (callee.toLocals (fieldValues fields ++ wordValues argumentWords)) callee.body,
          .call callee.results.length ls.values
            (callCallerLocals ls fields argumentWords)
            ([.localSet resultIndex] ++ rest) :: frames⟩ := by
  obtain ⟨fieldProgram, suffixProgram, fieldEmitted, suffixEmitted, bodyEq⟩ :=
    splitInstructionsAppend (source := source) (fn := fn) (labels := labels)
      (left := compileFixedClosureFields closureId decl arity captures.size params)
      (right := argumentCode ++ [.call (.declaration decl.name), .localSet resultId])
      bodyEmitted
  obtain ⟨argumentProgram', callProgram, argumentEmitted', callEmitted, suffixEq⟩ :=
    splitInstructionsAppend (source := source) (fn := fn) (labels := labels)
      (left := argumentCode)
      (right := [.call (.declaration decl.name), .localSet resultId]) suffixEmitted
  have argumentProgramEq : argumentProgram' = argumentProgram :=
    Except.ok.inj (argumentEmitted'.symm.trans argumentEmitted)
  subst argumentProgram'
  have callProgramEq : callProgram = [.call callIndex, .localSet resultIndex] := by
    simp only [instructions, instruction, callFound, resultLookup, bind,
      Except.bind, pure, Except.pure] at callEmitted
    exact (Except.ok.inj callEmitted).symm
  have bodyProgramEq :
      bodyProgram = fieldProgram ++ argumentProgram ++
        [.call callIndex, .localSet resultIndex] := by
    rw [bodyEq, suffixEq, callProgramEq]
    simp [List.append_assoc]
  have reached' : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start time = .inr ⟨store,
        .running ls (fieldProgram ++
          (argumentProgram ++ [.call callIndex, .localSet resultIndex] ++ rest)), frames⟩ := by
    rw [bodyProgramEq] at reached
    simpa [List.append_assoc] using reached
  obtain ⟨fields, lanesEq, related, afterFields⟩ :=
    projectClosureFields caps fit snapshot clean closureLookup closureLoad
      adapted resolved fieldEmitted reached'
  have fieldSize : fields.length = captures.size := by
    simpa using related.1
  have argumentSize : argumentWords.length = semanticArguments.size := by
    simpa only [List.size_toArray, List.length_map] using argumentRelated.1
  have arityExact : callee.numParams = captures.size + argumentWords.length := by
    omega
  let afterFieldLocals : Wasm.Locals :=
    {ls with values := (fieldValues fields).reverse ++ ls.values}
  have mappingAfterFields : HostedOperands.Word32LocalMap argumentLocals
      (fn.params.toList ++ fn.locals.toList) afterFieldLocals := by
    intro x word localValue
    obtain ⟨i, found, physical⟩ := mapping localValue
    exact ⟨i, found, by simpa [afterFieldLocals, HostedOperands.Word32LocalMap] using physical⟩
  have afterFieldsExact :
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
        (time + 2 * captures.size) =
        .inr ⟨store, .running afterFieldLocals
          (argumentProgram ++ [.call callIndex, .localSet resultIndex] ++ rest), frames⟩ := by
    simpa [afterFieldLocals, fieldSize] using afterFields
  have loaded := HostedOperands.load_segment hostedAtomic
      (fun s => s.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap)
      (source := source) (fn := fn) (labels := labels)
      (locals := argumentLocals) (fields := argumentWords)
      (code := argumentCode.toArray) (program := argumentProgram)
      argumentLoads argumentEmitted (by intro value; rfl) (by intro index; rfl)
      target.wasmModule hosts.env store afterFieldLocals mappingAfterFields
      ([.call callIndex, .localSet resultIndex] ++ rest) frames
  have loadedAt :
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
        (time + 2 * captures.size + argumentCode.length) =
        .inr ⟨store, .running
          {afterFieldLocals with values := (wordValues argumentWords).reverse ++
            afterFieldLocals.values}
          ([.call callIndex, .localSet resultIndex] ++ rest), frames⟩ := by
    have beforeEq :
        atTime (fun n state => targetStepWithTerminal hostedAtomic
          (fun s => s.host.runtime.trace) (readReturn cache)
          (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env n state)
          start (time + 2 * captures.size) =
        .inr ⟨store, .running afterFieldLocals
          (argumentProgram ++ ([.call callIndex, .localSet resultIndex] ++ rest)), frames⟩ := by
      simpa [returnMachine, List.append_assoc] using afterFieldsExact
    have run := loaded.2 start (time + 2 * captures.size) beforeEq
    simpa [returnMachine, wordValues, List.size_toArray] using run
  let callLocals : Wasm.Locals :=
    {afterFieldLocals with values := (wordValues argumentWords).reverse ++
      afterFieldLocals.values}
  have combinedValues :
      callLocals.values = (fieldValues fields ++ wordValues argumentWords).reverse ++ ls.values := by
    simp [callLocals, afterFieldLocals, List.reverse_append, List.append_assoc]
  have paramsLength : (fieldValues fields ++ wordValues argumentWords).length = callee.numParams := by
    simp only [List.length_append, fieldValues, wordValues, List.length_map]
    rw [fieldSize]
    omega
  let parameterStack := (wordValues argumentWords).reverse ++ (fieldValues fields).reverse
  have parameterStackSize : parameterStack.length = callee.numParams := by
    have sameLength : parameterStack.length =
        (fieldValues fields ++ wordValues argumentWords).length := by
      simp [parameterStack, fieldValues, wordValues, List.length_append]
      omega
    rw [sameLength, paramsLength]
  have callValues : callLocals.values = parameterStack ++ ls.values := by
    simpa [parameterStack, List.reverse_append, List.append_assoc] using combinedValues
  have callEntry :
      targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
        (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
        target.wasmModule hosts.env (time + 2 * captures.size + argumentCode.length)
        ⟨store, .running callLocals
          ([.call callIndex, .localSet resultIndex] ++ rest), frames⟩ =
      .inr ⟨store,
        .running (callee.toLocals (fieldValues fields ++ wordValues argumentWords))
          callee.body,
        .call callee.results.length ls.values callLocals
          ([.localSet resultIndex] ++ rest) :: frames⟩ := by
    have takeEq :
        (callLocals.values.take callee.numParams).reverse =
          fieldValues fields ++ wordValues argumentWords := by
      rw [callValues]
      rw [← parameterStackSize]
      have takePrefix : (parameterStack ++ ls.values).take parameterStack.length = parameterStack :=
        take_append_head parameterStack ls.values
      rw [takePrefix]
      simp [parameterStack, List.reverse_append]
    have dropEq : callLocals.values.drop callee.numParams = ls.values := by
      rw [callValues]
      rw [← parameterStackSize]
      exact drop_append_head parameterStack ls.values
    simp [targetStepWithTerminal, notImport, calleeFound, callLocals,
      takeEq, dropEq]
  refine ⟨fields, lanesEq, related, argumentRelated, ?_⟩
  rw [show time + 2 * captures.size + argumentCode.length + 1 =
      (time + 2 * captures.size + argumentCode.length) + 1 by omega,
    atTime_succ, loadedAt]
  simpa [returnMachine, callLocals, callCallerLocals, afterFieldLocals,
    wordValues, List.append_assoc] using callEntry

/-- A source `.call` created by exact closure saturation enters the same
compiled declaration as the actual target internal-call frame. This turns the
target entry equation into a `CodeImage` at the callee boundary. The caller
supplies the callee parameter image and heap relation; the source transition,
compiled target body, saved target frame, and code image are constructed here.
-/
theorem CodeImage.reenter_saturatedDeclaration
    {specMod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {sourceCall : Spec.State .bits32}
    {name : Name} {semanticArguments : Array (Spec.Value .bits32)}
    {specDecl : Spec.Decl} {env : Spec.Env .bits32}
    {result : ImpureType} {sourceBody : Spec.Code}
    {tables : ClosureTables} {seed map : AddrMap}
    {context : Fir.Wasm.Context} {source : Fir.Wasm.Module}
    {calleeSource : Fir.Wasm.Function} {calleeTarget : Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {targetStore : Wasm.Store Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {targetLocals : Wasm.Locals} {targetFrames : List StructuredWasmFrame}
    {targetAfter start : StructuredWasmState Host} {time : Nat}
    {compiled : List Fir.Wasm.Instruction} {targetBody outer : Wasm.Program}
    {E : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop}
    (sourceControl : sourceCall.control = .call name semanticArguments)
    (found : specMod.program.findDecl? name = some specDecl)
    (regular : (specMod.metaOf name).initClass = .regular)
    (nonempty : semanticArguments.isEmpty = false)
    (bound : Spec.bindParams [] specDecl.params semanticArguments = .ok env)
    (typed : ImpureType.ofExpr? specDecl.type = some result)
    (bodyEq : specDecl.value = .code sourceBody)
    (targetReached : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start time = .inr targetAfter)
    (targetState : targetAfter =
      ⟨targetStore, .running targetLocals calleeTarget.body, targetFrames⟩)
    (calleeCompiled : compileCode context sourceBody = .ok compiled)
    (calleeEmitted : instructions source calleeSource [] compiled = .ok targetBody)
    (calleeBody : calleeTarget.body = targetBody ++ outer)
    (localsEmpty : targetLocals.values = [])
    (trace : TraceRel event (view targetAfter.store.host.runtime.trace)
      (publicObservedTrace specMod sourceCall.rt.trace))
    (world : targetAfter.store.host.runtime.world = sourceCall.rt.world)
    (seedExtends : seed.Extends map)
    (heap : HeapRel tables sourceCall.rt.heap targetAfter.store.host.runtime.heap map)
    (charge : WithinCharge targetAfter.store.host.runtime.heap sourceCall.rt.heap)
    (entryImage : Nonempty
      (LocalImage map { env, result := some result } (fun _ => True)
        calleeSource targetLocals)) :
    ∃ sourceAfter : Spec.State .bits32,
      Spec.step specMod policy oracle sourceCall = .inr sourceAfter ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
        .inr targetAfter ∧
      CodeImage specMod tables seed context source calleeSource [] [] outer targetFrames
        view event sourceAfter targetAfter := by
  let sourceAfter : Spec.State .bits32 :=
    {sourceCall with control := .code {env, result := some result} sourceBody}
  have sourceStep := sourceRegularCall_code_step (mod := specMod) (policy := policy)
    (oracle := oracle) (st := sourceCall) (name := name) (args := semanticArguments)
    (decl := specDecl) (env := env) (result := result) (body := sourceBody)
    sourceControl found regular nonempty bound typed bodyEq
  refine ⟨sourceAfter, ?_, targetReached, ?_⟩
  · simpa [sourceAfter] using sourceStep
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [sourceAfter] using trace
    · simpa [sourceAfter] using world
    · rw [targetState]
    · refine ⟨{env, result := some result}, sourceBody, compiled, targetBody,
        targetLocals, map, ?_, calleeCompiled, calleeEmitted, ?_, ?_,
        seedExtends, ?_, charge, entryImage⟩
      · rfl
      · rw [targetState, calleeBody]
      · exact localsEmpty
      · simpa [sourceAfter] using heap

end FirTalos.HostedSteps
