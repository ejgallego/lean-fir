module

public import FirTalos.HostedDirectCall
import all FirTalos.HostedContinuation

/-!
# Reaching a named external call site

This file factors the argument-loading prefix for a nonempty named `.fap`.
The source step suspends at the named call, while the compiled target reaches
the numeric `.call` with exactly the corresponding concrete arguments and the
assignment and continuation still queued after it.
-/

@[expose] public section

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
