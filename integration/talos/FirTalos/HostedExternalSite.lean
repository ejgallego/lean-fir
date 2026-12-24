import FirTalos.HostedDirectCall

/-!
# Reaching a named external call site

This file factors the argument-loading prefix for a nonempty named `.fap`.
The source step suspends at the named call, while the compiled target reaches
the numeric `.call` with exactly the corresponding concrete arguments and the
assignment and continuation still queued after it.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

open scoped Fir.LeanIR.Spec.RC

open private split_program from FirTalos.HostedContinuation

variable {spell : Lean.Name → String}

/-- All static and reached-state facts for one nonempty named `.fap` site.
The map/image, heap, charge, and empty incoming stack come from `CodeImage`;
`atCall` records the actual numeric call with the assignment and continuation
still in front of the arbitrary outer program. -/
structure ExternalCallSite
    (mod : Spec.Module) (tables : ClosureTables) (seed : AddrMap)
    (source : Fir.Wasm.Module) (target : AdaptedModule)
    (fn : Fir.Wasm.Function) (labels : LabelContext)
    (outer : Wasm.Program) (frames : List StructuredWasmFrame)
    (E : Type) (view : Array ConcreteExternalEvent → Array E)
    (event : E → Observed → Prop)
    (sc : Spec.Scope .bits32) (d : LCNF.LetDecl .impure) (tail : Spec.Code)
    (callee : Name) (args : Array Spec.Arg) (st : Spec.State .bits32)
    (before initial : StructuredWasmState Host)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (env : Wasm.HostEnv Host) (spell : Lean.Name → String) (time : Nat)
    (oracle : Spec.ExternalOracle .bits32) where
  calleeDecl : Spec.Decl
  declarationFound : mod.program.findDecl? callee = some calleeDecl
  externalDeclaration : ∃ attr, calleeDecl.value = .extern attr
  rawArgs : Array (Spec.Value .bits32)
  sourceSuspended : ∃ letTy, ImpureType.ofExpr? d.type = some letTy ∧
    Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr
      ⟨.call callee rawArgs, .bind sc d.fvarId letTy tail :: st.frames, st.rt⟩
  sourceBindEnv : Spec.Env .bits32
  sourceBind : Spec.bindParams [] calleeDecl.params rawArgs = .ok sourceBindEnv
  sourceArgSize : args.size = calleeDecl.params.size
  rawArgSize : rawArgs.size = calleeDecl.params.size
  ls : Wasm.Locals
  am : AddrMap
  ext : seed.Extends am
  heap : HeapRel tables st.rt.heap before.store.host.runtime.heap am
  charge : WithinCharge before.store.host.runtime.heap st.rt.heap
  localImage : LocalImage am sc (fun _ => True) fn ls
  valuesEmpty : ls.values = []
  argCode : List Instruction
  argKinds : Array AbiKind
  argProgram : Wasm.Program
  restCode : List Instruction
  restProgram : Wasm.Program
  bodyCode : List Instruction
  bodyProgram : Wasm.Program
  bodyCompiled : compileCode (entryContext mod fn #[] none) (.let d tail) = .ok bodyCode
  bodyEmitted : instructions source fn labels bodyCode = .ok bodyProgram
  argsCompiled : compileDeclarationArguments (entryContext mod fn #[] none) calleeDecl args =
    .ok (argCode, argKinds)
  argsEmitted : instructions source fn labels argCode = .ok argProgram
  tailCompiled : compileCode (entryContext mod fn #[] none) tail = .ok restCode
  tailEmitted : instructions source fn labels restCode = .ok restProgram
  callIndex : Nat
  destination : Nat
  callResolved : callIndex? source (.declaration callee) = some callIndex
  destinationResolved : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId =
    some destination
  callSetEmitted : instructions source fn labels
      [.call (.declaration callee), .localSet d.fvarId] =
        .ok [.call callIndex, .localSet destination]
  bodyShape : bodyCode = argCode ++
    [.call (.declaration callee), .localSet d.fvarId] ++ restCode
  programShape : bodyProgram = argProgram ++
    [.call callIndex, .localSet destination] ++ restProgram
  concreteArgs : List ConcreteValue
  boundArgs : List (Spec.Value .bits32)
  concreteArgsLength : concreteArgs.length = calleeDecl.params.size
  boundArgsLength : boundArgs.length = calleeDecl.params.size
  sourceBindShape : sourceBindEnv =
    (Spec.RC.pairs calleeDecl.params.toList boundArgs).reverse
  argumentTrace : TraceRel (SpecValueRel am) concreteArgs.toArray boundArgs.toArray
  adapted : adapt source spell = .ok target
  startAt : atTime (returnMachine cache trap target.wasmModule env) initial time =
    .inr before
  beforeControl : before.control = .running ls (bodyProgram ++ outer)
  savedFrames : before.frames = frames
  atCall : atTime (returnMachine cache trap target.wasmModule env) initial
      (time + calleeDecl.params.size) =
    .inr ⟨before.store,
      .running { ls with values :=
        (concreteArgs.map fun c => physicalOfLane c.toLaneValue).reverse }
        ([.call callIndex, .localSet destination] ++ restProgram ++ outer),
      frames⟩

/-- A successful source suspension and source parameter binding determine the
exact reached numeric call prefix of a nonempty `.fap`, for an arbitrary outer
program and frame stack. -/
theorem CodeImage.externalSite
    {E : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop} {tables : ClosureTables} {seed : AddrMap}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    {callee : Name} {args : Array Spec.Arg} {st : Spec.State .bits32}
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {target : AdaptedModule} {stack : List Wasm.Value} {outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {before initial : StructuredWasmState Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {env : Wasm.HostEnv Host} {time : Nat}
    {rawArgs : Array (Spec.Value .bits32)} {calleeDecl : Spec.Decl}
    {calleeEnv : Spec.Env .bits32}
    (current : CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels
      stack outer frames view event st before)
    (ctrl : st.control = .code sc (.let d tail))
    (value : d.value = .fap callee args)
    (nonempty : args.isEmpty = false)
    (declarationFound : mod.program.findDecl? callee = some calleeDecl)
    (externalDeclaration : ∃ attr, calleeDecl.value = .extern attr)
    (suspended : ∃ letTy, ImpureType.ofExpr? d.type = some letTy ∧
      Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr
        ⟨.call callee rawArgs,
          .bind sc d.fvarId letTy tail :: st.frames, st.rt⟩)
    (bound : Spec.bindParams [] calleeDecl.params rawArgs = .ok calleeEnv)
    (erasedArgs : ∀ (i : Nat) p a,
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → a = .erased)
    (adapted : adapt source spell = .ok target)
    (reached : atTime (returnMachine cache trap target.wasmModule env) initial time =
      .inr before)
    (emptyStack : stack = []) :
    Nonempty (ExternalCallSite mod tables seed source target fn labels outer frames E view event
      sc d tail callee args st before initial cache trap env spell time oracle) := by
  subst stack
  obtain ⟨sc', body, code, program, ls, am, state, compiled, emitted, running,
    stackEq, ext, heap, charge, ⟨localImage⟩⟩ := current.code
  rw [ctrl] at state
  cases state
  have rawEval : args.mapM sc.arg = .ok rawArgs := by
    obtain ⟨letTy, letType, step⟩ := suspended
    cases hArgs : args.mapM sc.arg with
    | error err =>
      cases err <;>
        simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, ctrl, value,
          letType, hArgs, Spec.need, Bind.bind, Except.bind] at step
    | ok values =>
      have valuesEq : values = rawArgs := by
        simpa [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, ctrl, value,
          letType, hArgs, Spec.need, Bind.bind, Except.bind, pure, Except.pure] using step
      subst rawArgs
      rfl
  obtain ⟨calleeDecl', argCode, argKinds, restCode,
      found', argsCompiled, tailCompiled, bodyShape⟩ :=
    directCall_lowered value nonempty compiled
  have declEq : calleeDecl' = calleeDecl := Option.some.inj (found'.symm.trans declarationFound)
  subst calleeDecl'
  rw [bodyShape, List.append_assoc] at emitted
  obtain ⟨argProgram, afterArgs, argsEmitted, afterArgsEmitted, codeEq⟩ :=
    split_program emitted
  subst program
  obtain ⟨callProgram, restProgram, callSetEmitted, tailEmitted, afterArgsShape⟩ :=
    split_program afterArgsEmitted
  have callShape : ∃ callIndex destination,
      callIndex? source (.declaration callee) = some callIndex ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some destination ∧
      callProgram = [.call callIndex, .localSet destination] := by
    simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure]
      at callSetEmitted
    cases hCall : callIndex? source (.declaration callee) with
    | none => simp [hCall, throw] at callSetEmitted
    | some callIndex =>
      cases hDest : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId with
      | none => simp [hCall, hDest, throw] at callSetEmitted
      | some destination =>
        simp only [hCall, hDest, Except.ok.injEq] at callSetEmitted
        exact ⟨callIndex, destination, rfl, rfl, callSetEmitted.symm⟩
  obtain ⟨callIndex, destination, callResolved, destinationResolved, rfl⟩ := callShape
  have hStart : atTime (returnMachine cache trap target.wasmModule env) initial time =
      .inr ⟨before.store, .running ls
        (argProgram ++ ([.call callIndex, .localSet destination] ++ restProgram ++ outer)),
        frames⟩ := by
    have hRun := running
    have hSaved := current.saved
    cases before with
    | mk store control savedFrames =>
      simp only at hRun hSaved reached
      subst control
      subst savedFrames
      simpa [afterArgsShape, List.append_assoc] using reached
  obtain ⟨concreteArgs, boundArgs, concreteLen, boundLen, envShape,
      argumentTrace, atCall⟩ :=
    directCall_eval_args argsCompiled argsEmitted localImage stackEq rawEval bound erasedArgs hStart
  refine ⟨{
    calleeDecl := calleeDecl
    declarationFound := declarationFound
    externalDeclaration := externalDeclaration
    rawArgs := rawArgs
    sourceSuspended := suspended
    sourceBindEnv := calleeEnv
    sourceBind := bound
    sourceArgSize := ?_
    rawArgSize := (Spec.RC.bindParams_typed bound).1.symm
    ls := ls
    am := am
    ext := ext
    heap := heap
    charge := charge
    localImage := localImage
    valuesEmpty := stackEq
    argCode := argCode
    argKinds := argKinds
    argProgram := argProgram
    restCode := restCode
    restProgram := restProgram
    bodyCode := code
    bodyProgram := argProgram ++ [.call callIndex, .localSet destination] ++ restProgram
    bodyCompiled := compiled
    bodyEmitted := by simpa [bodyShape, afterArgsShape, List.append_assoc] using emitted
    argsCompiled := argsCompiled
    argsEmitted := argsEmitted
    tailCompiled := tailCompiled
    tailEmitted := tailEmitted
    callIndex := callIndex
    destination := destination
    callResolved := callResolved
    destinationResolved := destinationResolved
    callSetEmitted := callSetEmitted
    bodyShape := bodyShape
    programShape := rfl
    concreteArgs := concreteArgs
    boundArgs := boundArgs
    concreteArgsLength := concreteLen
    boundArgsLength := boundLen
    sourceBindShape := envShape
    argumentTrace := argumentTrace
    adapted := adapted
    startAt := reached
    beforeControl := by simpa [afterArgsShape, List.append_assoc] using running
    savedFrames := current.saved
    atCall := atCall
  }⟩
  · unfold compileDeclarationArguments at argsCompiled
    by_cases hSize : args.size = calleeDecl.params.size
    · exact hSize
    · have hNe : (args.size != calleeDecl.params.size) = true := by simp [hSize]
      simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at argsCompiled

/-! ## Matching the site arguments to the source request -/

/-- The concrete operands recorded at a call site represent the request
arguments selected by an actual host rule. The actual source suspension fixes
the raw call operands; `Inputs.bind` and the site's binding equation then
identify their canonical bound values with the request array. -/
theorem ExternalCallSite.argumentTrace_of_rule
    {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {fn : Fir.Wasm.Function} {labels : LabelContext}
    {outer : Wasm.Program} {frames : List StructuredWasmFrame}
    {E : Type} {view : Array ConcreteExternalEvent → Array E}
    {event : E → Observed → Prop}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    {callee : Name} {args : Array Spec.Arg} {st : Spec.State .bits32}
    {before initial : StructuredWasmState Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {env : Wasm.HostEnv Host} {spell : Lean.Name → String} {time : Nat}
    {oracle : Spec.ExternalOracle .bits32}
    {q : Spec.Request .bits32}
    (site : ExternalCallSite mod tables seed source target fn labels outer frames E view event
      sc d tail callee args st before initial cache trap env spell time oracle)
    (rule : Spec.HostRule mod q)
    (calleeEq : callee = q.name)
    (actualSuspended : ∃ letTy, ImpureType.ofExpr? d.type = some letTy ∧
      Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr
        ⟨.call q.name q.args,
          .bind sc d.fvarId letTy tail :: st.frames, st.rt⟩)
    (inputs : Spec.RC.Inputs q.params.toList q.args.toList) :
    TraceRel (SpecValueRel site.am) site.concreteArgs.toArray q.args := by
  subst callee
  obtain ⟨_, decl, found, _, params, _⟩ := rule.dispatch
  have same := Option.some.inj (found.symm.trans site.declarationFound)
  subst decl
  have rawEq : site.rawArgs = q.args := by
    obtain ⟨_,_,siteStep⟩ := site.sourceSuspended
    obtain ⟨_,_,actualStep⟩ := actualSuspended
    have eq := congrArg Spec.State.control (Sum.inr.inj (siteStep.symm.trans actualStep))
    exact (Spec.Control.call.inj eq).2
  have bound := site.sourceBind
  rw [← params,rawEq] at bound
  have pairs := site.sourceBindShape.symm.trans (Except.ok.inj (bound.symm.trans inputs.bind))
  rw [params] at pairs
  have aligned := congrArg (List.map Prod.snd) (List.reverse_inj.mp pairs)
  have length : site.boundArgs.length ≤ site.calleeDecl.params.toList.length :=
    by simp [site.boundArgsLength]
  have n : q.args.toList.length ≤ site.calleeDecl.params.toList.length := by
    rw [← params,inputs.length]
  simp only [Spec.RC.pairs,List.map_map,Function.comp_def] at aligned
  change (site.calleeDecl.params.toList.zip site.boundArgs).map Prod.snd =
    (site.calleeDecl.params.toList.zip q.args.toList).map Prod.snd at aligned
  rw [List.map_snd_zip length,List.map_snd_zip n] at aligned
  simpa [aligned] using site.argumentTrace

end FirTalos.HostedSteps
