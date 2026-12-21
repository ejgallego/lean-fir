import FirBlueprint.Targets.PapEvaluatedDispatch
import FirBlueprint.Targets.PapSharing
import FirBlueprint.Targets.ClosureAddresses
import FirBlueprint.Targets.ClosureApplicationTotal
import FirBlueprint.Targets.AdapterReturn
import Fir.Wasm.Emit.ClosureDispatch
import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.CallRefinement
import FirBlueprint.Targets.PapProjectionReturn
import FirBlueprint.Targets.BoxedRead
import FirTalos.Correctness.StructuredWasmAdequacy
import Fir.LeanIR.InterpreterExamples
import FirBlueprint.Targets.PapRealization
import FirBlueprint.Targets.PapBoxPrologue

/-! Source and host execution of a PAP through an intermediary. The
UInt64 box has a coarser compiler local than its use. Check both target
filters and both ownership modes through exported execution. The returned address distinguishes
the two boxes even when they carry the same payload. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirTalos.Concrete FirTalos.Correctness
open FirTalos (findFVar? functionTerminal)

namespace PapSourceTest

private def target := decl `project
  #[param x LCNF.ImpureType.void, param y objType, param z objType] objType (.code (.return y))
private def applyDecl := letDecl r objType (.fvar j #[.fvar z])
private def freshBox := letDecl z LCNF.ImpureType.tobject (.box u64Type x)
-- Select either the receiver box or the callback result for the final read.
private def selected (keepBox : Bool) := if keepBox then z else r

private def applyCode (keepBox : Bool) : LCNF.Code .impure := .let applyDecl (.return (selected keepBox))
private def body (keepBox : Bool) : LCNF.Code .impure := .let freshBox (applyCode keepBox)
private def receiver (keepBox : Bool) := decl `apply #[param x u64Type, param j objType] objType (.code (body keepBox))
private def kinds : Array AbiKind := #[.erased, .object, .object]
private def inputs : Array (LCNF.Arg .impure) := #[.erased, .fvar p]
private def boxDecl := letDecl p LCNF.ImpureType.tobject (.box u64Type u)
private def makePap := letDecl c objType (.pap `project inputs)
private def invoke := letDecl r objType (.fap `apply #[.fvar u, .fvar c])
private def code : LCNF.Code .impure := .let invoke (.return r)

private structure Route where
  shared : Bool
  keepBox : Bool

private def direct : Route := ⟨false, false⟩

private def passCode (shared : Bool) : LCNF.Code .impure :=
  if shared then .inc c 1 false false code else code

private def entryCode (shared : Bool) : LCNF.Code .impure :=
  .let boxDecl (.let makePap (passCode shared))

private def mainDecl (shared : Bool) := decl `main #[param u u64Type] objType (.code (entryCode shared))

private def owner := mainDecl false

private def start (route : Route) (n : UInt64) : MachineState :=
  { program := ⟨#[target, receiver route.keepBox, mainDecl route.shared]⟩
    control := .code (entryCode route.shared)
    env := [(u, .scalar (.uint64 n))] }
private def boxed (route : Route) (n : UInt64) : MachineState :=
  (start route n).continueWith (alloc {} (.boxed u64Type (.scalar (.uint64 n)))).1
    (bind (start route n).env p (.object (.heap (start route n).runtime.nextLocation))) (.let makePap (passCode route.shared))
private def caps (route : Route) (n : UInt64) : Array Value :=
  #[.erased, .object (.heap (start route n).runtime.nextLocation)]

example : boxResultKind u64Type .tobject = .tobject := rfl
example : kindsRefine #[.erased, .tobject] (kinds.extract 0 2) = false := by decide +kernel
example : kindsRefine #[.object, .object] (kinds.extract 0 2) = false := by decide +kernel

private def capture (route : Route) (n : UInt64) : Capture (boxed route n) `project target kinds (caps route n) where
  start := start route n
  extra := [(p, .object)]
  entry := {
    name := `main, owner := mainDecl route.shared, body := (entryCode route.shared), kinds := #[.uint64]
    inputs := #[.scalar (.uint64 n)]
    found := rfl, internal := rfl, control := rfl, bind := rfl
    params := by
      simp [start, mainDecl, decl, declarationParameterKinds?, List.mapM_cons]
      rfl
    typed := .cons .uint64 .nil }
  actual := #[.erased, .object]
  decl := makePap
  args := inputs
  cont := passCode route.shared
  preparation := .step (d := boxDecl) (k := .let makePap (passCode route.shared)) (s := start route n)
    (v := .object (.heap (start route n).runtime.nextLocation))
    (rt := (alloc {} (.boxed u64Type (.scalar (.uint64 n)))).1)
    .nil rfl .heapBox rfl
  control := rfl
  pap := rfl
  found := rfl
  params := by
    simp [boxed, MachineState.continueWith, start, target, kinds,
      Fir.LeanIR.InterpreterExamples.decl, declarationParameterKinds?, List.mapM_cons]
    rfl
  classified := by simp [inputs, supportedArgKind?, findLocalKind?, List.mapM_cons]
  fits := by decide +kernel
  read := by simp [inputs, evalArgs, List.mapM_cons, evalArg, boxed,
    MachineState.continueWith, caps, Bind.bind, Except.bind, Pure.pure, Except.pure]
  short := by decide

example (route : Route) (n : UInt64) :
    FirTalos.Concrete.SemanticValuesAtAbi [.erased, .object] (caps route n).toList :=
  (capture route n).allocate.2.2

-- The stronger W6 condition on allocations excludes this descriptor,
-- even on the unpadded program with the exact same target definition.
example (route : Route) :
    ¬ ClosureAllocationAbiCompatible (start route 0).program `project 3 #[.erased, .tobject] := by
  rintro ⟨d,ks,find,params,_,refines⟩
  have found : (start route 0).program.findDecl? `project = some target := rfl
  rw [found] at find
  cases find
  have typed : declarationParameterKinds? (start route 0).program target = some kinds :=
    (capture route 0).params
  rw [typed] at params
  cases params
  have fail : kindsRefine #[.erased, .tobject] (kinds.extract 0 2) = false := by decide +kernel
  exact Bool.false_ne_true (fail.symm.trans refines)

-- The pass proof below checks this state against the actual increment.
private def passed (route : Route) (n : UInt64) : MachineState :=
  let bound := (capture route n).bound
  let cell : HeapCell :=
    { object := .closure `project 3 (caps route n), rc := if route.shared then 2 else 1 }
  let rt := { bound.runtime with heap :=
    ((boxed route n).runtime.nextLocation, cell) :: (boxed route n).runtime.heap }
  bound.continueWith rt bound.env code

private def hop (route : Route) (n : UInt64) : NamedHop (capture route n) where
  before := passed route n
  pass := by
    rcases route with ⟨shared, _⟩
    cases shared
    · exact .direct
    · exact .retain (n := 1) (check := false) (k := code) rfl rfl
  decl := invoke
  cont := .return r
  name := `apply
  args := #[.fvar u, .fvar c]
  values := #[.scalar (.uint64 n), .object (.heap (boxed route n).runtime.nextLocation)]
  receiver := receiver route.keepBox
  body := body route.keepBox
  env := [(j, .object (.heap (boxed route n).runtime.nextLocation)), (x, .scalar (.uint64 n))]
  actual := #[.uint64, .object]
  kinds := #[.uint64, .object]
  params := by
    simp [boxed, MachineState.continueWith, start, receiver, decl,
      declarationParameterKinds?, List.mapM_cons]
    rfl
  classified := by
    simp [List.mapM_cons, supportedArgKind?]
    rfl
  fits := by decide +kernel
  index := 1
  control := rfl
  call := rfl
  read := by
    simp [evalArgs, List.mapM_cons, evalArg, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  found := rfl
  internal := rfl
  distinct := by simp [receiver, decl, param, x, j]
  bound := rfl
  valid := by change 1 < 2; decide
  position := rfl

private def ready (route : Route) (n : UInt64) : MachineState :=
  let st := (hop route n).entry
  st.continueWith (alloc st.runtime (.boxed u64Type (.scalar (.uint64 n)))).1
    (bind st.env z (.object (.heap st.runtime.nextLocation))) (applyCode route.keepBox)

private theorem operands (route : Route) (n : UInt64) :
    OperandSteps (hop route n).entry (ready route n) ([(z, .object)]) :=
  .step (d := freshBox) (k := applyCode route.keepBox) (s := (hop route n).entry)
    (v := .object (.heap (hop route n).entry.runtime.nextLocation))
    (rt := (alloc (hop route n).entry.runtime (.boxed u64Type (.scalar (.uint64 n)))).1)
    .nil rfl .heapBox rfl

private def pending (route : Route) (n : UInt64) : MachineState :=
  { pushBindFrame (ready route n) applyDecl (.return (selected route.keepBox)) with
    control := .invokeValue (.object (.heap (boxed route n).runtime.nextLocation))
      #[.object (.heap (hop route n).entry.runtime.nextLocation)] }

private def advance (st : MachineState) : MachineState :=
  match coreStep st with
  | .next next => next
  | _ => st

private def ctx (route : Route) (n : UInt64) : Fir.Wasm.Context :=
  { program := (start route n).program, cachedDeclarations := #[]
    localKinds := [(x, .uint64), (j, .object), (z, .tobject), (r, .object)] }

private theorem receiverClean (route : Route) (n : UInt64) :
    Fir.LeanIR.ImpureHygiene.declHygienic (hop route n).receiver = true := by
  change Fir.LeanIR.ImpureHygiene.declHygienic (receiver route.keepBox) = true
  cases route.keepBox <;> cbv

-- Parameter 1 is the closure. A second box in the receiver must preserve it.
private theorem entryPaths (route : Route) (n : UInt64)
    (site : SaturatedClosureCallSite (ctx route n) applyDecl (ready route n).env)
    (closure : site.closureId = (hop route n).parameter)
    (row : site.args = #[.fvar z])
    (vs : site.semanticArgs = #[.object (.heap (hop route n).entry.runtime.nextLocation)]) :
    (∃ fuel, NamedEntry.CoreSteps fuel (start route n) (advance (pending route n))) ∧
    CallbackSource (ready route n) (advance (pending route n)) applyDecl (.return (selected route.keepBox)) target
      (caps route n ++ site.semanticArgs) (.return y) ∧
    takeClosureApplication (replayBoxes (hop route n).before.runtime (receiverBox n))
      (boxed route n).runtime.nextLocation =
      .ok ((advance (pending route n)).runtime, target.name, kinds.size, caps route n) ∧
    (∃ rc, 1 ≤ rc ∧ findCell? (advance (pending route n)).runtime.heap
      (hop route n).before.runtime.nextLocation =
      some {Fir.Wasm.Concrete.semanticBoxCell (.uint64 n) with rc}) ∧
    ∀ filter, PapCoverage (ctx route n).program filter →
      PrefixDispatch (hop route n) n (selectSite filter site) filter
        (withState (CallbackReady [(z, .object)] site.args site.semanticArgs
          .object (CallbackState (advance (pending route n)))) NumericHop.callerFrame) := by
  refine Exists.elim ((hop route n).dispatch_of_evaluated site
    (k := .return (selected route.keepBox)) (body := .return y) (result := .object)
    rfl (receiverClean route n) ?_ (operands route n) rfl closure ?_ rfl ?_ ?_ ?_ rfl rfl ?_
    ?_ n ?_ rfl) ?_
  · simp [target, decl, param, x, y, z]
  · intro actual classified
    have expected : actual = #[AbiKind.object] := by
      rw [row] at classified
      simp [supportedArgKind?, findLocalKind?, List.mapM_cons] at classified
      exact classified.symm
    rw [expected]
    change kindsRefine #[.object] (kinds.extract 2 3) = true
    decide +kernel
  · apply (capture route n).live_of_inputs
    intro _ _ _ _ _ id arg clear
    simp [capture, inputs] at arg
    subst id
    contradiction
  · change [target, receiver route.keepBox, mainDecl route.shared].Pairwise (fun a b => a.name ≠ b.name)
    simp [target, receiver, mainDecl, decl]
  · rfl
  · have result : AbiKind.object = site.resultKind := Except.ok.inj site.kindEq
    rw [← result]
    rfl
  · intro l _ _ older
    exact False.elim (Nat.not_lt_zero l older)
  · intro count check k h
    change Control.code (passCode route.shared) = _ at h
    unfold passCode at h
    split at h <;> cases h
    decide +kernel
  · rintro t ⟨step, paths⟩
    rw [vs] at step
    change coreStep (pending route n) = .next t at step
    simp only [advance, step]
    exact paths

namespace Compiled

open Fir.Wasm.Concrete
private def program (route : Route) := (start route 0).program

private def filterFor (route : Route) (early : Bool) := if early then some (targets (program route)) else none

private theorem coverage (route : Route) (early : Bool) :
    PapCoverage (program route) (filterFor route early) := by
  cases early
  · exact fun _ _ _ _ _ _ => True.intro
  · exact papCoverage_targets _

private def artifact (route : Route) (early : Bool) := do
  let sm ← (lowerWithClosureTargetFilter (program route) (filterFor route early)).toOption
  let m ← (FirTalos.adapt sm).toOption
  let hosts ← (FirTalos.Concrete.resolveHosts sm).toOption
  pure (sm,m,hosts)

open FirBlueprint.Targets.ClosureExportNames

private theorem applyPrinted : (`apply : Name).toString = "apply" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

attribute [local cbv_eval] projectPrinted applyPrinted mainPrinted

private def receiverCtx (route : Route) (early : Bool) :=
  selectContext (ctx route 0) (filterFor route early)

private def mainBindings : LocalKinds := [(u,.uint64), (p,.tobject), (c,.object), (r,.object)]

private def ownerCtx (route : Route) (early : Bool) := { receiverCtx route early with localKinds := mainBindings }

private def tailCode : Wasm.Program := [.localSet 3, .localGet 3, .ret]
private def selectedSlot (route : Route) := if route.keepBox then 2 else 3
private def receiverTail (route : Route) : Wasm.Program :=
  [.localSet 3, .localGet (selectedSlot route), .ret]
private def selectedLocation (route : Route) (n : UInt64) : Location :=
  if route.keepBox then (hop route n).entry.runtime.nextLocation
  else (start route n).runtime.nextLocation

-- Leave only the export and layout checks for this concrete invocation.
private def rows (route : Route) (early : Bool) : Prop :=
  match artifact route early with
  | none => False
  | some (sm,m,_) =>
    match sm.functions[2]?, m.wasmModule.funcs[2]? with
    | some caller, some entry =>
      caller.name = `main ∧
      FirTalos.callIndex? sm (.runtime (.box .uint64 .tobject)) = some 0 ∧
      sm.imports.size ≤ UInt32.size ∧
      entry.numParams = 1 ∧ entry.results.length = 1 ∧
      m.wasmModule.findExport "main" = some (m.wasmModule.imports.length + 2) ∧
      entry.locals = [.i32, .i32, .i32]
    | _,_ => False


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem builds (route : Route) (early : Bool) : rows route early := by
  rcases route with ⟨shared, keepBox⟩
  cases shared <;> cases keepBox <;> cases early <;> cbv

private def frame (n : UInt64) (word : Word32) (stack : List Wasm.Value) : Wasm.Locals :=
  ⟨[.i64 n], [.i32 (UInt32.ofNat word.value), .i32 0, .i32 0], stack⟩

-- Exercise the full remaining address space after the prologue box,
-- the two-slot closure (including the erased slot) and the receiver box.
private def spareBytes : Nat :=
  wordModulus - (heapBase + boxScalarAllocationBytes +
    (ClosureLayout.ofCaptures #[.erased, .object]).allocationBytes + boxScalarAllocationBytes)

example : spareBytes = 4294966144 := by decide +kernel

-- Keep the callback entry visible in the path from the first caller
-- instruction through both returns, including the intermediate witness.
private def returnPath (route : Route) (n : UInt64) (early : Bool) (stack : List Wasm.Value)
    (frames : List StructuredWasmFrame) : Prop :=
  ∃ v : NumericHop (hop route n) n,
    lowerWithClosureTargetFilter (program route) (filterFor route early) = .ok v.sm ∧
    ∃ entry, v.m.wasmModule.funcs[2]? = some entry ∧ entry.numParams = 1 ∧
      entry.results.length = 1 ∧
      v.m.wasmModule.findExport "main" = some (v.m.wasmModule.imports.length + 2) ∧
      entry.body = [.localGet 0,.call 0,.localSet 1] ++ v.code ++ tailCode ∧
      FinitePath (StructuredWasmStep v.m.wasmModule v.hosts.env) 3
        ⟨initialStore v.sm v.m.wasmModule,
          .running {entry.toLocals [.i64 n] with values := stack} entry.body, frames⟩
        ⟨v.initial, .running v.ls (v.code ++ tailCode), frames⟩ ∧
    (∃ heap word,
      let init := initialStore v.sm v.m.wasmModule
      boxScalar init.host.runtime.heap (.uint64 n) = .ok (heap,word) ∧
      v.initial = replaceHeap init heap ∧ v.ls = frame n word stack) ∧
    let t := advance (pending route n)
    let old := Value.object (.heap (start route n).runtime.nextLocation)
    (∃ count, NamedEntry.CoreSteps count (start route n) t) ∧
    NamedEntry.CoreSteps 2 t (resumeReceiver (ready route n) t applyDecl (.return (selected route.keepBox)) old) ∧
    NamedEntry.CoreSteps 2 (resumeReceiver (ready route n) t applyDecl (.return (selected route.keepBox)) old)
      ((hop route n).restored t (.object (.heap (selectedLocation route n)))) ∧
    ∃ cost sf fn st ls w saved ret, ∃ receiverLocals callerLocals : Wasm.Locals, ∃ physical,
      st.host.runtime.heap.AddressSpaceBudget spareBytes ∧
      sf ∈ v.sm.functions ∧ sf.name = `project ∧ FirTalos.function v.sm sf = .ok fn ∧
      FirTalos.Concrete.StateRelated sf (advance (pending route n)).runtime
        (advance (pending route n)).env st ls w ∧
      FinitePath (StructuredWasmStep v.m.wasmModule v.hosts.env) cost
        ⟨v.initial, .running v.ls (v.code ++ tailCode), frames⟩
        ⟨st, .running ls fn.body, saved ++ frames⟩ ∧
      (∃ rc, 1 ≤ rc ∧ findCell? t.runtime.heap (selectedLocation route n) =
        some {semanticBoxCell (.uint64 n) with rc}) ∧
      PhysicalValueRel w .object physical (.object (.heap (selectedLocation route n))) ∧
      receiverLocals.get (selectedSlot route) = some physical ∧
      (∃ callback, receiverLocals.get 3 = some callback ∧ PhysicalValueRel w .object callback old ∧
        isSharedStep st [callback] = .Return [.i32 (if route.shared then 1 else 0)] st ∧
        (route.keepBox = true → physical ≠ callback)) ∧
      FinitePath (StructuredWasmStep v.m.wasmModule v.hosts.env) ret
        ⟨st, .running ls fn.body, saved ++ frames⟩
        ⟨st, .running {receiverLocals with values := []} (.localGet 3 :: receiverTail route),
          .call v.receiver.results.length v.ls.values callerLocals tailCode :: frames⟩ ∧
      (∃ restored : Wasm.Locals,
        FinitePath (StructuredWasmStep v.m.wasmModule v.hosts.env) 6
          ⟨st, .running {receiverLocals with values := []} (.localGet 3 :: receiverTail route),
            .call v.receiver.results.length v.ls.values callerLocals tailCode :: frames⟩
          ⟨st, .running restored [.localGet 3, .ret], frames⟩ ∧
        lookup ((hop route n).restored t (.object (.heap (selectedLocation route n)))).env c =
          some (.object (.heap (boxed route n).runtime.nextLocation)) ∧
        restored.get v.slot = some (.i32 (UInt32.ofNat v.addr.value)) ∧
        if route.shared then
          LivePap t.runtime (boxed route n).runtime.nextLocation `project 3 (caps route n) ∧
          ∃ header, st.host.runtime.heap.readLiveHeader v.addr = .ok header ∧
            header.kind = .closure ∧ header.refCount.toNat = 1 ∧ header.persistent = false
        else st.host.runtime.heap.readLiveHeader v.addr = .error (.deadObject v.addr)) ∧
      FinitePath (StructuredWasmStep v.m.wasmModule v.hosts.env) 8
        ⟨st, .running {receiverLocals with values := []} (.localGet 3 :: receiverTail route),
          .call v.receiver.results.length v.ls.values callerLocals tailCode :: frames⟩
        ⟨st, .returning (physical :: stack), frames⟩

-- No module, site, allocation or local-read assumptions. Exercise both
-- dispatch routes of entryPaths on an arbitrary UInt64 and preserved caller stack.
private theorem checksReturn (route : Route) (early : Bool) (n : UInt64) (stack : List Wasm.Value)
    (frames : List StructuredWasmFrame) : returnPath route n early stack frames := by
  have built := builds route early
  unfold rows artifact at built
  cases l : lowerWithClosureTargetFilter (program route) (filterFor route early) with
  | error _ => simp [l, Except.toOption] at built
  | ok sm =>
  cases a : FirTalos.adapt sm with
  | error _ => simp [l, a, Except.toOption] at built
  | ok m =>
  cases res : FirTalos.Concrete.resolveHosts sm with
  | error _ => simp [l, a, res, Except.toOption] at built
  | ok hosts =>
  simp only [l, a, res, Except.toOption, Bind.bind, Option.bind, Pure.pure] at built
  split at built
  · rename_i caller entry hCaller hEntry
    obtain ⟨mainName, expectedIndex, imports, num, results, exported, zeroes⟩ := built
    have unique : (ctx route n).program.NamesUnique := by
      change [target, receiver route.keepBox, mainDecl route.shared].Pairwise (fun a b => a.name ≠ b.name)
      simp [target, receiver, mainDecl, decl]
    obtain ⟨ps, ls⟩ := lowered_layout (d := mainDecl route.shared) (name := `main) (code := (entryCode route.shared))
      unique rfl l (Array.mem_of_getElem? hCaller) mainName rfl
      [(u,.uint64)] [(p,.tobject), (c,.object), (r,.object)] (by cbv) (by rcases route with ⟨shared, _⟩; cases shared <;> cbv)
    have bindings : functionBindings caller = mainBindings := by
      rw [functionBindings, ps, ls]; rfl
    have paramSize : caller.params.size = 1 := by rw [← Array.length_toList, ps]; rfl
    have localSize : caller.locals.size = 3 := by rw [← Array.length_toList, ls]; rfl
    obtain ⟨raw, origin, entryEq⟩ := adapted_body (program := program route) (d := mainDecl route.shared) (name := `main) (code := (entryCode route.shared))
      unique rfl rfl l a hCaller mainName hEntry
    have explicit : ExplicitReturn (entryCode route.shared) := by
      apply ExplicitReturn.bind
      apply ExplicitReturn.bind
      unfold passCode
      split
      · exact ExplicitReturn.inc (ExplicitReturn.bind ExplicitReturn.ret)
      · exact ExplicitReturn.bind ExplicitReturn.ret
    rw [FirBlueprint.Targets.functionTerminalOfFinalReturn sm caller
          (explicit.last (d := mainDecl route.shared) (name := `main) unique rfl rfl l
          (Array.mem_of_getElem? hCaller) mainName),
      List.append_nil] at entryEq
    have cache : cachedDeclarationNames (program route) = #[] := by
      rcases route with ⟨shared, _⟩; cases shared <;> cbv
    have context : loweredContext (program route) (filterFor route early) caller = ownerCtx route early := by
      unfold loweredContext
      rw [bindings, cache]
      rfl
    rw [context] at origin
    obtain ⟨result, src, boxId, dst, _, resultKind, _, first, boxIndex, toSlot, more, introEq⟩ :=
      CodeAdapted.box_eq (decl := boxDecl) (ty := u64Type) (x := u) (kind := .uint64)
        (k := .let makePap (passCode route.shared)) rfl rfl origin
    have kind : result = .tobject := (Except.ok.inj resultKind).symm
    subst result
    have source : src = 0 := by rw [bindings] at first; exact (Option.some.inj first).symm
    have dest : dst = 1 := by rw [bindings] at toSlot; exact (Option.some.inj toSlot).symm
    subst src dst
    let init := initialStore sm m.wasmModule
    let iw := initialWitness sm.closureDispatch sm.closureDescriptors
    let startLocals := ({entry.toLocals [.i64 n] with values := stack} : Wasm.Locals)
    have startRel : FirTalos.Concrete.StateRelated caller {} [(u, .scalar (.uint64 n))]
        init startLocals iw := by
      refine ⟨ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sm), rfl, ?_⟩
      intro id v hit
      rw [bindings]
      simp only [lookup, beq_iff_eq] at hit
      split at hit
      · rename_i same
        have uEq : u = id := congrArg FVarId.mk same
        subst id
        cases hit
        exact ⟨0, .uint64, _, rfl, rfl, rfl, .word64 .uint64⟩
      · contradiction
    have initialSize : ConcreteLocalFrameAligned caller {} [(u, .scalar (.uint64 n))]
        init startLocals iw := by
      refine ⟨paramSize.symm, ?_⟩
      simp [startLocals, Wasm.Function.toLocals, zeroes, localSize]
    let bytes := (ClosureLayout.ofCaptures (capture route n).actual).allocationBytes + boxScalarAllocationBytes
    have budget : init.host.runtime.heap.AddressSpaceBudget
        (boxScalarAllocationBytes + (bytes + spareBytes)) := by
      refine ⟨by change 0 < heapBase; decide +kernel, ?_⟩
      change heapBase + (boxScalarAllocationBytes +
        ((ClosureLayout.ofCaptures #[.erased, .object]).allocationBytes +
          boxScalarAllocationBytes + spareBytes)) ≤ wordModulus
      decide +kernel
    obtain ⟨heap, word, post, w, boxedStep, writeFirst, _, ext, _, _, reserve, state, size, prologue⟩ :=
      boxUInt64Prologue (n := n) (reserve := bytes + spareBytes) a res startRel initialSize budget rfl first toSlot
        (by rw [bindings]; rfl) boxIndex
    have wrote : startLocals.set? 1 (.i32 (UInt32.ofNat word.value)) = some (frame n word stack) := by
      simp only [startLocals, Wasm.Function.toLocals, zeroes]
      rfl
    cases Option.some.inj (wrote.symm.trans writeFirst)
    let setup : HopStart (boxed route n) := {
      sm, m, hosts, adapted := a, resolved := res, caller, ctx := ownerCtx route early
      program := rfl, aligned := localLayoutAligned_of_localKinds bindings.symm, labels := []
      initial := replaceHeap init heap, ls := frame n word stack, w, state
      dispatch := ext.closureDispatch, descriptors := ext.closureDescriptors
      installed := rfl, layouts := rfl }
    obtain ⟨rows, j, tail, sf, call, slot, continuation, rfl, atR, sameR, params, dst,
        adaptedCall, compiledR, arity⟩ :=
      (hop route n).realize setup (n := n) (x := x)
        (box := freshBox) (tail := applyCode route.keepBox)
        unique l more size imports (by change 3 < UInt32.size; decide +kernel)
        (reserve.weaken (Nat.le_add_right bytes spareBytes)) rfl rfl rfl
    let v := rows.hop
    have closure : (functionBindings caller)[v.slot]?.map Prod.snd = some AbiKind.object := by
      have binder : findFVar? (functionBindings caller) c = some v.slot := v.binder
      rw [bindings] at binder ⊢
      have atC : v.slot = 2 := Option.some.inj binder.symm
      rw [atC]; rfl
    have index : j = 3 := by
      change FirTalos.findFVar? (functionBindings caller) r = some j at slot
      rw [bindings] at slot
      exact Option.some.inj slot.symm
    subst j
    obtain ⟨kind, _, _, pos, lane, rfl⟩ :=
      CodeAdapted.return_eq (result := r) v.aligned continuation
    cases Option.some.inj (slot.symm.trans pos)
    have out : kind = .object := by
      change (functionBindings caller)[3]?.map Prod.snd = some kind at lane
      rw [bindings] at lane
      exact Option.some.inj lane.symm
    subst kind
    have mainBody : entry.body = [.localGet 0,.call boxId,.localSet 1] ++ v.code ++ tailCode := by
      rw [entryEq, introEq]
      rfl
    refine ⟨v, l, entry, hEntry, num, results, exported, ?_, ?_,
      ⟨heap, word, boxedStep, rfl, rfl⟩, ?_⟩
    · -- Keep the independent layout regression on the first import.
      have atZero := Option.some.inj (boxIndex.symm.trans expectedIndex)
      exact atZero ▸ mainBody
    · rw [mainBody]
      exact prologue (v.code ++ tailCode) frames
    have memR : sf ∈ sm.functions := Array.mem_of_getElem? atR
    obtain ⟨pr, lr⟩ := lowered_layout (d := receiver route.keepBox) (name := `apply) (code := body route.keepBox)
      unique rfl l memR sameR rfl [(x,.uint64), (j,.object)] [(z,.tobject), (r,.object)]
      (by cbv) (by cbv)
    have layoutR : functionBindings sf = (ctx route 0).localKinds := by
      rw [functionBindings, pr, lr]; rfl
    let boxPrefix : Wasm.Program := [.localGet v.input, .call v.boxId, .localSet v.dst]
    change v.receiver.body = boxPrefix ++ (call ++ functionTerminal sm sf) at compiledR
    have direct : ExplicitReturn (body route.keepBox) := by
      repeat' apply ExplicitReturn.bind
      exact ExplicitReturn.ret
    rw [FirBlueprint.Targets.functionTerminalOfFinalReturn sm sf
          (direct.last (d := receiver route.keepBox) (name := `apply) unique rfl rfl l
          memR sameR),
      List.append_nil] at compiledR
    have contextR : loweredContext (program route) (filterFor route early) sf = receiverCtx route early := by
      unfold loweredContext
      rw [layoutR, cache]
      rfl
    change CodeAdapted (loweredContext (program route) (filterFor route early) sf)
      sm sf [] (applyCode route.keepBox) call at adaptedCall
    change findFVar? (functionBindings sf) z = some v.dst at dst
    -- Evaluating the row with just the new binding gives both reads.
    have row : evalArgs [(z, .object (.heap (hop route n).entry.runtime.nextLocation))] #[.fvar z] =
        .ok #[.object (.heap (hop route n).entry.runtime.nextLocation)] := by
      simp [evalArgs, evalArg, lookup, List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure]
    obtain ⟨evaluated, inputs⟩ :=
      (readsBoxInputs.singleton_iff (operands route n) rfl rfl dst).mp row
    have atCall := (hop route n).adaptedSite (decl := applyDecl)
      (k := .return (selected route.keepBox)) unique l memR sameR (receiverClean route n)
      (operands route n) rfl rfl rfl evaluated adaptedCall
    rw [contextR] at adaptedCall
    change loweredContext (boxed route n).program (filterFor route early) sf = _ at contextR
    rw [contextR] at atCall
    obtain ⟨chosen, atParam, argsAt, _, vs⟩ := atCall
    obtain ⟨toCallback, source, taken, liveBox, paths⟩ :=
      entryPaths route n (selectSite none chosen) atParam argsAt vs
    have shape : v.receiverPrefix boxPrefix :=
      ⟨(hop route n).distinctBoxSlot params (by change j.name ≠ z.name; decide) dst,
        [], [], rfl, rfl, rfl⟩
    have reads : readsBoxInputs [(z,.object)] sf v.dst chosen.args = true := argsAt ▸ inputs
    obtain ⟨code, i, j, numeric, ri, readSlot, sameCall⟩ :=
      dispatchReturning (id := selected route.keepBox) chosen adaptedCall
    have receiverBody : v.receiver.body = boxPrefix ++ (code ++ [.localSet i, .localGet j, .ret]) := by
      rw [compiledR, sameCall]
    have reached := NumericHop.Dispatch.project (paths _ (coverage route early) v) rfl unique source
      (sf := sf) (ri := i) (code := code) l params numeric shape receiverBody ri reads
      tailCode frames
    -- Only the concrete layout regression needs the numeric slot values.
    have dstEq : v.dst = 2 := by rw [layoutR] at dst; exact Option.some.inj dst.symm
    rw [dstEq] at dst
    have actual : i = 3 := by rw [layoutR] at ri; exact Option.some.inj ri.symm
    subst i
    have actualRead : j = selectedSlot route := by
      rw [layoutR] at readSlot
      rcases route with ⟨_, keepBox⟩; cases keepBox <;> exact Option.some.inj readSlot.symm
    subst j
    obtain ⟨value,hit,_,steps,after,ls,saved,w',physical,next,misses,loads,supplied,
      _,_,runtime,clear,growth,⟨mapped,spare⟩,layout,_,broad,boxRead,write,get,src,fn,callee,inner,mem,same,row,related,path,resumed⟩ := reached
    have old : lookup (advance (pending route n)).env y =
        some (.object (.heap (start route n).runtime.nextLocation)) := by
      rcases route with ⟨shared, _⟩; cases shared <;> rfl
    cases Option.some.inj (old.symm.trans hit)

    have producer := (hop route n).originEnv chosen (operands route n)
      (actual := #[.object]) (by
        rw [argsAt]
        simp [supportedArgKind?, findLocalKind?, List.mapM_cons]) source
    have callback := (broad rfl).ofSemanticValueAtAbi (producer y .object rfl hit)
    -- The sharing observation uses the physical word returned by the
    -- callback and the store reached by this same dispatch. The callback
    -- itself is a projection and never executes a sharing instruction.
    have sharing : isSharedStep after [physical] =
        .Return [.i32 (if route.shared then 1 else 0)] after := by
      let parent : HeapCell :=
        { object := .closure `project 3 (caps route n), rc := if route.shared then 2 else 1 }
      have headAt : findCell? (replayBoxes (hop route n).before.runtime (receiverBox n)).heap
          (boxed route n).runtime.nextLocation = some parent := by
        rcases route with ⟨shared, _⟩; cases shared <;> rfl
      have prior : findCell? (replayBoxes (hop route n).before.runtime (receiverBox n)).heap
          (start route n).runtime.nextLocation = some (semanticBoxCell (.uint64 n)) := by
        rw [NamedHop.olderCell _ _ (by change 0 < 1; decide)]
        rfl
      have decision := isShared_after_take taken headAt (child := (start route n).runtime.nextLocation)
        (by simp [caps]) (by change (0 : Nat) ≠ 1; decide) prior rfl (by intro; exact Nat.zero_lt_one)
      have probe := decision.2 runtime callback
      rw [clearFailure_of_none clear] at probe
      rcases route with ⟨shared, _⟩; cases shared <;> exact probe
    -- The fresh word comes from the pre-write local at the post-take
    -- witness. The write itself supplies the callback word.
    rw [dstEq] at boxRead
    have survivor : ∃ output,
        PhysicalValueRel w' .object output (.object (.heap (selectedLocation route n))) ∧
        next.get (selectedSlot route) = some output ∧
        lookup (bind (ready route n).env applyDecl.fvarId
          (.object (.heap (start route n).runtime.nextLocation))) (selected route.keepBox) =
          some (.object (.heap (selectedLocation route n))) ∧
        (route.keepBox = true → output ≠ physical) := by
      obtain ⟨found, word, read, rel⟩ := survivingLocal
        (env := (ready route n).env) (by decide : z.name ≠ r.name)
        dst ri write boxRead (by rfl)
        (.object (.heap (start route n).runtime.nextLocation))
      rcases route with ⟨shared, keepBox⟩
      cases keepBox
      · exact ⟨physical, callback, get, rfl, by simp⟩
      · have fresh := rel.ofSemanticValueAtAbi (expected := .object) .object
        exact ⟨word, fresh, read, found, fun _ =>
          differentHeapWords runtime.heap.witnessWellFormed (by change (2 : Nat) ≠ 0; decide)
            fresh callback⟩
    obtain ⟨output, returned, read, bound, different⟩ := survivor
    obtain ⟨callerSteps, restored, suffix, written, focus, localRead⟩ :=
      NumericHop.tailFocus (p := v) (t := advance (pending route n)) (decl := applyDecl)
        (ck := .object) (frames := frames) toCallback (operands route n)
        runtime clear growth layout mapped closure (.inl rfl) lane slot returned get read bound size
        (CodeAdapted.withSuffix (targetSuffix := []) continuation)
    obtain ⟨ref, raw⟩ := localRead (by change r.name ≠ c.name; decide)
    obtain ⟨remaining, before, _, status⟩ := v.headerAfterTake taken runtime mapped
    refine ⟨toCallback,steps,callerSteps,_,src,fn,after,callee,w',inner,_,next,saved,output,
      spare spareBytes reserve,mem,same,row,related,path,?_,returned,read,⟨physical,get,callback,sharing,different⟩,
      resumed, ⟨restored, ?_, ref, raw, ?_⟩, ?_⟩
    · rcases route with ⟨shared, keepBox⟩
      cases keepBox
      · apply boxAfterTake (payload := .uint64 n) (count := 1) _ taken
        rw [NamedHop.olderCell _ _ (by change 0 < 1; decide)]
        rfl
      · exact liveBox
    · rw [show v.receiver.results.length = 1 from arity .object rfl]
      exact written
    · have initial : (findCell? (hop route n).before.runtime.heap
          (boxed route n).runtime.nextLocation).map (·.rc) =
          some (if route.shared then 2 else 1) := by
        rcases route with ⟨shared, _⟩; cases shared <;> rfl
      rw [before] at initial
      have cnt := Option.some.inj initial
      change 1 + remaining = if route.shared then 2 else 1 at cnt
      cases bit : route.shared <;> simp [bit] at cnt
      · have zero : remaining = 0 := by omega
        subst remaining
        exact status
      · have one : remaining = 1 := by omega
        subst remaining
        exact status
    rw [show v.receiver.results.length = 1 from arity .object rfl]
    obtain ⟨_,_,_,last,_,_,finish,yielded,_,_,stackEq⟩ :=
      ConcreteStructuredCodeFocus.advance_return (module := v.m.wasmModule)
        (hostEnv := v.hosts.env) (externals := rejectExternals)
        (result := r) v.aligned (by rfl) focus
    -- Address uniqueness at this heap value, without assuming tagged uniqueness.
    obtain ⟨addr, rfl, oldAddr⟩ := returned.heapAddress
    obtain ⟨_, rfl, fresh⟩ := yielded.valueRelated.heapAddress
    cases Option.some.inj (oldAddr.symm.trans fresh)
    have eq : last = ⟨after, .returning (.i32 (UInt32.ofNat addr.value) :: v.ls.values), frames⟩ := by
      change last.frames = frames at stackEq
      rw [← stackEq, ← suffix, ← yielded.targetControlEq, ← yielded.targetStoreEq]
    rw [eq] at finish
    exact written.trans finish
  · contradiction

-- Connect the same path to the actual exported function. This uses the
-- adapter's adequacy proof, including Wasm.run's caller suffix convention.
private theorem checkExport (route : Route) (early : Bool) (n : UInt64) (stack : List Wasm.Value) :
    let t := advance (pending route n)
    let old := Value.object (.heap (selectedLocation route n))
    (∃ count, ∀ impl fuel, count ≤ fuel →
      runProgram fuel impl (program route) `main #[.scalar (.uint64 n)] =
        .done (observe t (.returned old))) ∧
    ∃ sm m hosts idx bound st bits,
      lowerWithClosureTargetFilter (program route) (filterFor route early) = .ok sm ∧
      FirTalos.adapt sm = .ok m ∧ FirTalos.Concrete.resolveHosts sm = .ok hosts ∧
      m.wasmModule.findExport "main" = some idx ∧ st.host.failure? = none ∧
      st.host.runtime.heap.AddressSpaceBudget spareBytes ∧
      readBoxedScalar st.host.runtime.heap .uint64 (Word32.ofUInt32 bits) = .ok (.uint64 n) ∧
      ∀ fuel, bound ≤ fuel → Wasm.run fuel m.wasmModule idx
        (initialStore sm m.wasmModule) (.i64 n :: stack) hosts.env =
        .Success (.i32 bits :: stack) st := by
  intro t old
  obtain ⟨v, l, entry, found, num, results, exported, _, pre, _, ⟨count, toCallback⟩, returned, callerSteps, cost, sf, fn, st, ls,
    w, saved, ret, receiverLocals, callerLocals, physical, spare, _, _, _, rel, path, ⟨rc, _, live⟩, related,
    _, _, resume, _, finish⟩ := checksReturn route early n [] []
  refine ⟨⟨count + 1 + (2 + 4), ?_⟩, ?_⟩
  · intro impl fuel enough
    have initial : coreStep (initialState (program route) `main #[.scalar (.uint64 n)]) =
        .next (start route n) := rfl
    exact finish_caller (env := (hop route n).before.env) (joins := (hop route n).before.joins) impl (.step initial toCallback) (decl := applyDecl)
      returned (id := r) callerSteps enough
  let m := v.m.wasmModule
  let i := m.imports.length + 2
  have internal : m.imports[i]? = none := List.getElem?_eq_none (by unfold i; omega)
  have atIndex : m.funcs[i - m.imports.length]? = some entry := by
    simpa [i] using found
  have startEq := functionEntry_eq_toLocals entry (initialStore v.sm m) [.i64 n] stack num.symm
  have entered : FinitePath (StructuredWasmStep m v.hosts.env) 3
      (StructuredWasmState.functionEntry entry (initialStore v.sm m) (.i64 n :: stack))
      ⟨v.initial, .running v.ls (v.code ++ tailCode), []⟩ := by
    rw [show Wasm.Value.i64 n :: stack = [Wasm.Value.i64 n].reverse ++ stack from rfl, startEq]
    exact pre
  have complete := (((entered.trans path).trans resume).trans finish).trans
    (FinitePath.single .haltReturn)
  obtain ⟨bound, run⟩ := StructuredWasmStep.finitePath_run_of_adapt v.adapted internal atIndex complete
  obtain ⟨addr, rfl, mapped⟩ := related.heapAddress
  obtain ⟨_, _, decoded, _⟩ := liveBoxRead (scalar := .uint64 n) (persistent := false) (n := rc)
    rel.1.heap mapped live
  refine ⟨v.sm, v.m, v.hosts, i, bound, st, UInt32.ofNat addr.value, l, v.adapted, v.resolved, exported, rel.2.1, spare, ?_, ?_⟩
  · rw [Word32.ofUInt32_ofNat_value]
    exact decoded
  · intro fuel enough
    simpa [results, num] using run fuel enough

end Compiled

-- Omitting the erased slot leaves the receiver box eight bytes short.
-- These W6 operations use a valid frontier with 120 bytes of headroom.
-- No process needs to materialize the symbolic linear memory.
open Fir.Wasm.Concrete in
private theorem shortByOneSlot (n : UInt64) :
    ∃ first : MemoryState, first.FrontierInvariant ∧ first.AddressSpaceBudget 120 ∧
      ∃ mid child last parent,
        boxScalar first (.uint64 n) = .ok (mid, child) ∧
        allocateClosure mid #[`project] #[#[.erased, .object]] `project 3 #[.erased, .object]
          #[.word32 Word32.zero, .word32 child] = .ok (last, parent) ∧
        boxScalar last (.uint64 n) = .error (.target (.addressSpaceExhausted (wordModulus + 8))) := by
  obtain ⟨first, valid, near⟩ : ∃ first : MemoryState,
      first.FrontierInvariant ∧ first.heapCursor = wordModulus - 120 := by
    let edge := wordModulus - 120
    refine ⟨⟨Array.replicate edge 0, edge⟩, ⟨by decide +kernel, ?_, ?_⟩, rfl⟩
    · simp
    · intro i lo hi
      simp only [Array.size_replicate] at hi
      exact False.elim (Nat.not_lt_of_ge lo hi)
  have budget : first.AddressSpaceBudget 120 :=
    ⟨by rw [near]; decide +kernel, by rw [near]; decide +kernel⟩
  obtain ⟨mid, child, box, left⟩ := valid.boxScalar_eq_ok_of_budget (.uint64 n) budget (by decide +kernel)
  refine ⟨first, valid, budget, mid, child, ?_⟩
  rw [boxScalar_of_tagged_disallowed _ _ rfl] at box
  have next := (allocateBoxedScalar_objectRel _ _ _ _ valid box).1
  have typed : ∀ (i : Nat) (k : AbiKind) (v : LaneValue), (#[AbiKind.erased, .object])[i]? = some k →
      (#[LaneValue.word32 Word32.zero, .word32 child])[i]? = some v →
      LaneValue.valueType v = AbiKind.valueType k := by
    intro i k v kind value
    have bound : i < 2 := (Array.getElem?_eq_some_iff.mp kind).choose
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> cases Option.some.inj kind <;> cases Option.some.inj value <;> rfl
  obtain ⟨last, parent, ok, _⟩ := allocateClosure_withReserve
    (function := `project) (dispatch := #[`project]) (descriptors := #[#[.erased, .object]])
    (fieldKinds := #[.erased, .object]) (captures := #[.word32 Word32.zero, .word32 child])
    (arity := 3) (reserve := 32) (targetId := 0) (descriptorId := 0) next
    left (by cbv) (by cbv) rfl (by change 2 < 3; decide) (by decide +kernel) typed
  refine ⟨last, parent, by rw [boxScalar_of_tagged_disallowed _ _ rfl, box], ok, ?_⟩
  obtain ⟨_, op, _, cursor⟩ := allocateBoxedScalar_decompose _ _ _ _ box
  rw [MemoryState.allocateObject_extent op, valid.allocateObject_address op, near] at cursor
  obtain ⟨addr, size, _⟩ := allocateClosure_extent ok
  rw [addr, cursor] at size
  have noRoom : last.allocate boxScalarAllocationBytes =
      .error (.addressSpaceExhausted (wordModulus + 8)) := by
    unfold MemoryState.allocate
    rw [size]
    rfl
  rw [boxScalar_of_tagged_disallowed _ _ rfl]
  unfold allocateBoxedScalar MemoryState.allocateObject
  dsimp only
  unfold boxScalarAllocationBytes at noRoom
  rw [noRoom]
  rfl

-- Raw semantic heaps can alias the parent. The represented caller
-- theorem separately rules this out for allocations it just made.
namespace CaptureCounts

-- This covers direct transfer and zero increments for arbitrary inputs,
-- including an inherited pointer to a dead cell.
example {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {values : Array Value} (a : Capture s fn d ks values)
    (unshared : ∀ n check k, a.bound.control = .code (.inc a.decl.fvarId n check false k) →
      n = 0) :
    a.SharedCapturesLive := by
  apply a.live_of_inputs
  intro n check k inc positive
  exact False.elim ((Nat.ne_of_gt positive) (unshared n check k inc))

private def limit : Nat := UInt32.size - 1
private def self : Array Value := #[.object (.heap 0)]
private def cycle : RuntimeState :=
  { heap := [(0, { object := .closure `project 2 self, rc := limit })], nextLocation := 1 }

-- The decrement happens first. A blanket bound before the decrement
-- would reject this successful take at the largest count.
example : CaptureRoom cycle 0 self := by
  intro l cell mem found _
  simp [self] at mem
  subst l
  cases Option.some.inj found
  decide +kernel

example : takeClosureApplication cycle 0 = .ok (cycle, `project, 2, self) := by rfl

private def repeated : Array Value := #[.object (.heap 1), .erased, .object (.heap 1)]
private def child (rc : Nat) : HeapCell := { object := .boxed u64Type (.scalar (.uint64 19)), rc }
private def heapAt (owners rc : Nat) : RuntimeState :=
  { heap := [(0, { object := .closure `project 4 repeated, rc := owners }), (1, child rc)]
    nextLocation := 2 }

-- Two different entry variables alias. A third is shadowed in the
-- preparation, and the erased argument does not contribute a retain.
private def inherited : Array Value :=
  inheritedOperands [(x, .object (.heap 1)), (y, .object (.heap 1)), (z, .object (.heap 1))]
    [(z, .object)] #[.fvar x, .erased, .fvar z, .fvar y]

private theorem inherited_eq : inherited = #[.object (.heap 1), .object (.heap 1)] := by rfl

example : InitialCaptureRoom (heapAt 2 (limit - 2)) inherited := by
  intro l cell mem _ found _
  rw [inherited_eq] at mem
  simp at mem
  subst l
  cases Option.some.inj found
  decide +kernel

example (owners : Nat) : ¬ InitialCaptureRoom (heapAt owners (limit - 1)) inherited := by
  intro room
  have bad := room 1 (child (limit - 1)) (by
    rw [inherited_eq]
    simp) (by change 1 < 2; decide) rfl rfl
  exact (by decide +kernel : ¬ (limit - 1 + 2 < UInt32.size)) bad

-- The uniform matcher premise is conservative on the exclusive branch.
-- That branch consumes the parent and does not increment the aliases.
example : takeClosureApplication (heapAt 1 (limit - 1)) 0 =
    .ok ({ heap := [(0, { object := .closure `project 4 repeated, rc := 0, live := false }),
      (1, child (limit - 1))], nextLocation := 2 }, `project, 4, repeated) := by rfl

-- Two retains fit exactly. The erased entry contributes nothing.
example : CaptureRoom (heapAt 2 (limit - 2)) 0 repeated := by
  intro l cell mem found _
  simp [repeated] at mem
  subst l
  cases Option.some.inj found
  decide +kernel

example : takeClosureApplication (heapAt 2 (limit - 2)) 0 =
    .ok (heapAt 1 limit, `project, 4, repeated) := by rfl

example : ¬ CaptureRoom (heapAt 2 (limit - 1)) 0 repeated := by
  intro room
  have bad := room 1 (child (limit - 1)) (by simp [repeated]) rfl rfl
  exact (by decide +kernel : ¬ (limit - 1 + 2 < UInt32.size)) bad

-- With just one slot left the second retain violates the concrete
-- capacity condition, even though source reference counts use Nat.
example : ¬ Fir.Wasm.Concrete.ClosureRetainCapacity
    (heapAt 1 (limit - 1)) repeated.toList := by
  intro room
  have bad := room [.object (.heap 1), .erased] 1 [] (heapAt 1 limit) (child limit) rfl rfl rfl rfl
  exact (by decide +kernel : ¬ (limit + 1 < UInt32.size)) bad

-- Source counts need not fit a Wasm word.
example : takeClosureApplication (heapAt 2 (limit - 1)) 0 =
    .ok (heapAt 1 UInt32.size, `project, 4, repeated) := by rfl

example : takeClosureApplication (heapAt 0 1) 0 =
    .error (.referenceCountUnderflow 0) := by rfl

-- A persistent capture is never incremented, even at the limit.
-- Lookups select the first cell when a raw heap repeats a key.
private def shadowed (owners : Nat) (alive : Bool) : RuntimeState :=
  { heap := [(0, { object := .closure `project 4 repeated, rc := owners }),
             (1, { child limit with persistent := true, live := alive }), (1, child 7)]
    nextLocation := 2 }

example : takeClosureApplication (shadowed 2 true) 0 =
    .ok (shadowed 1 true, `project, 4, repeated) := by rfl

example : takeClosureApplication (shadowed 2 false) 0 =
    .error (.deadObject 1) := by rfl

-- A persistent or exclusively owned closure bypasses the retain fold.
private def orphan (persistent live : Bool) (rc : Nat) : RuntimeState :=
  { heap := [(0, { object := .closure `project 4 repeated, persistent, live, rc })]
    nextLocation := 1 }

example : takeClosureApplication (orphan true true 0) 0 =
    .ok (orphan true true 0, `project, 4, repeated) := by rfl

example : takeClosureApplication (orphan false true 1) 0 =
    .ok (orphan false false 0, `project, 4, repeated) := by rfl

example : takeClosureApplication (orphan false true 2) 0 =
    .error (.deadObject 1) := by rfl

-- Both missing references are ignored exactly for the two transfer
-- cases. This tests necessity as well as sufficiency for arbitrary counts.
example (p : Bool) (rc : Nat) :
    (∃ after, takeClosureApplication (orphan p true rc) 0 =
      .ok (after, `project, 4, repeated)) ↔ p = true ∨ rc = 1 := by
  let receiver : HeapCell := { object := .closure `project 4 repeated, persistent := p, rc }
  rw [takeClosureApplication_iff (cell := receiver) rfl rfl rfl]
  cases p <;> simp [receiver, repeated, orphan, findCell?, List.mem_cons]
  omega

-- A raw transfer may ignore a missing reference at the allocation
-- cursor. Such a closure cannot be live in a represented source heap.
open Fir.Wasm.Concrete in
example (heap : MemoryState) (w : RefinementWitness) (p : Bool) (rc : Nat) :
    ¬ LiveHeapRel heap w (orphan p true rc) := by
  intro related
  let receiver : HeapCell := { object := .closure `project 4 repeated, persistent := p, rc }
  have lt := closureCapturesBeforeNext (loc := 0) (cell := receiver)
    (fn := `project) (arity := 4) (captures := repeated) related rfl rfl rfl
    1 (by simp [repeated])
  exact Nat.lt_irrefl 1 lt

-- Every occurrence of a persistent cell sees the original count.
-- These are raw states. The executable test uses markPersistent, which
-- sets the count to zero.
private def frozenAt (owners rc : Nat) : RuntimeState :=
  { heap := [(0, { object := .closure `project 4 repeated, rc := owners }),
             (1, { child rc with persistent := true })], nextLocation := 2 }

-- One spare increment is enough for two occurrences.
example : CaptureRoom (frozenAt 2 (limit - 1)) 0 repeated := by
  intro loc cell mem found _
  simp [repeated] at mem
  subst loc
  cases Option.some.inj found
  decide +kernel

example : Fir.Wasm.Concrete.ClosureRetainCapacity
    (frozenAt 1 (limit - 1)) repeated.toList := by
  apply (closureRetainCapacity_iff_counts (after := frozenAt 1 (limit - 1)) rfl).mpr
  intro loc cell mem found _
  simp [repeated] at mem
  subst loc
  cases Option.some.inj found
  decide +kernel

-- No spare increment. The source succeeds but the W6 condition fails.
example : takeClosureApplication (frozenAt 2 limit) 0 =
    .ok (frozenAt 1 limit, `project, 4, repeated) := by rfl

example : ¬ Fir.Wasm.Concrete.ClosureRetainCapacity (frozenAt 1 limit) repeated.toList := by
  intro room
  have bound := (closureRetainCapacity_iff_counts (after := frozenAt 1 limit) rfl).mp room
  have bad := bound 1 { child limit with persistent := true } (by simp [repeated]) rfl rfl
  exact (by decide +kernel : ¬ (limit + 1 < UInt32.size)) bad

-- The W6 predicate only tests reachable prefixes. A missing or released
-- first capture blocks the check at the second, full ordinary cell.
private def blocked : List Value := [.object (.heap 2), .object (.heap 1)]

private def blockedHeap (missing : Bool) : RuntimeState :=
  let rt := heapAt 1 limit
  if missing then rt else
    { rt with heap := (2, { child 0 with live := false }) :: rt.heap, nextLocation := 3 }

example (missing : Bool) : ¬ RetainCounts (blockedHeap missing) blocked := by
  intro room
  have bad := room 1 (child limit) (by simp [blocked]) (by cases missing <;> rfl) rfl
  exact (by decide +kernel : ¬ (limit + 1 < UInt32.size)) bad

example (missing : Bool) : Fir.Wasm.Concrete.ClosureRetainCapacity (blockedHeap missing) blocked := by
  intro prior l rest before cell split ran found live
  cases prior with
  | nil =>
    simp [blocked] at split
    cases split.1
    cases ran
    cases missing
    · cases found
      cases live
    · cases found
  | cons v tail =>
    simp only [blocked, List.cons_append, List.cons.injEq] at split
    cases split.1
    cases missing <;> cases ran

end CaptureCounts

-- An independent unfiltered call site for the negative control.
private def directSite (n : UInt64) :
    SaturatedClosureCallSite (ctx direct n) applyDecl (ready direct n).env where
  closureId := j
  closureKind := .object
  sourceClosure := .object (.heap (boxed direct n).runtime.nextLocation)
  args := #[.fvar z]
  argumentCode := [.localGet z]
  argumentKinds := #[.tobject]
  semanticArgs := #[.object (.heap (hop direct n).entry.runtime.nextLocation)]
  resultKind := .object
  valueEq := rfl
  kindEq := rfl
  closureCompiled := rfl
  argumentsCompiled := rfl
  argumentsEvaluated := by
    simp [evalArgs, evalArg, ready, MachineState.continueWith, List.mapM_cons,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  nonempty := rfl
  sourceLookup := rfl
  resultCompiled := rfl
  selectedTargetsFromProgram := fun mem => mem

-- The production criterion fails on this same entry for every n.
-- This is independent of its restriction on the fixed capture descriptor.
example (n : UInt64) :
    ¬ Nonempty (SaturatedClosureCallResolution (ctx direct n) (ready direct n).runtime (directSite n)) := by
  intro witness
  have criterion : CallRefinement (directSite n) target kinds 2 := by
    have iff := resolution_iff_refinement (directSite n) (rt := (ready direct n).runtime)
      (loc := 1) (fn := `project) (arity := 3) (fixed := caps direct n)
      (target := target) (ks := kinds) (body := .return y)
      (callee := (advance (pending direct n)).env)
      rfl rfl rfl rfl rfl (capture direct n).params rfl rfl rfl rfl (by
        change target ∈ [target,(receiver false),owner]
        exact List.mem_cons_self)
    exact iff.mp witness
  have bad : kindsRefine #[.tobject] (kinds.extract 2 3) = false := by decide +kernel
  exact Bool.false_ne_true (bad.symm.trans criterion.1)

-- Source boxing accepts a scalar whose constructor disagrees with the supplied type.
example : (box {} LCNF.ImpureType.uint64 (.scalar (.uint8 7))).isOk = true := rfl

example : ¬ RepresentableBoxes [(LCNF.ImpureType.uint64, .scalar (.uint8 7))] := by
  intro valid
  obtain ⟨scalar, heap, eq⟩ := valid _ (List.mem_singleton_self _)
  have value := congrArg Prod.snd eq
  cases scalar <;> cases heap <;> cases value

-- For arbitrary UInt64 payloads a byte reservation suffices. The predecessor
-- runtime is before the named call. No box success or new address is assumed.
open Fir.Wasm.Concrete in
example (n : UInt64) {first : ConcreteRuntimeState} {w : RefinementWitness}
    (related : ConcreteRuntimeRel first w (hop direct n).before.runtime)
    (room : first.heap.AddressSpaceBudget boxScalarAllocationBytes) :
    ∃ last next, w.Extends next ∧ ConcreteRuntimeRel last next (pending direct n).runtime := by
  have valid : RepresentableBoxes [(u64Type, .scalar (.uint64 n))] := by
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨.uint64 n, rfl, rfl⟩
  obtain ⟨last, run, _⟩ := PhysicalBoxes.of_budget related valid (reserve := 0) (by simpa using room)
  exact ⟨last, run.refines related⟩

-- A preceding live target has the same arity and capture count. It
-- returns the receiver's new box instead of the captured box.
run_cmd do
  for shared in [false, true] do
    for bad in [false, true] do
      let other := decl `other target.params objType (.code (.return z))
      let first := letDecl s objType (.pap `other inputs)
      let last := if shared then LCNF.Code.inc c 1 false false code else code
      let main := decl `main #[param u u64Type] objType (.code <|
        .let boxDecl <| .let first <| .let makePap last)
      let selected := if bad then
          { target with params := target.params.set! 2 (param z u64Type) }
        else target
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[other, selected, receiver false, main]⟩
      let some ks := declarationParameterKinds? prog selected | throwError "missing row"
      unless kindsRefine #[.object] (ks.extract 2 ks.size) == !bad do
        throwError "unused incompatible parameter passed classification"
      let .done obs := runProgram 24 rejectExternals prog `main #[.scalar (.uint64 7)]
        | throwError "unexpected timeout"
      unless obs.outcome == .returned (.object (.heap 0)) do
        throwError "wrong target or argument order"
      let some old := findCell? obs.heap 1 | throwError "missing other cell"
      let some called := findCell? obs.heap 2 | throwError "missing called cell"
      unless old.live && old.rc == 1 && called.live == shared &&
          called.rc == (if shared then 1 else 0) do
        throwError "wrong cell or ownership case"

-- The same erased value may arrive in a variable. Raw compilation
-- reads that local, while the partial application emits a constant.
private def variableInputs : Array (LCNF.Arg .impure) := #[.fvar s, .fvar p]

private def variableCtx : Fir.Wasm.Context :=
  { program := ⟨#[target]⟩, cachedDeclarations := #[]
    localKinds := [(s, .erased), (p, .tobject)] }

example : compileArgs variableCtx variableInputs =
    .ok ([.localGet s, .localGet p], #[.erased, .tobject]) := rfl

private theorem variable_capture : compilePartialArguments variableCtx target variableInputs =
    .ok ([.i32Const .erased 0, .localGet p], #[.erased, .tobject]) := by
  cbv

example (l : Location) :
    PapOperands variableCtx target variableInputs
      [(s, .erased), (p, .object (.heap l))]
      #[.erased, .object (.heap l)] #[.erased, .tobject] := by
  apply papOperands_typed (ks := #[.erased, .object, .object]) _ _ variable_capture
  · simp [variableInputs, evalArgs, List.mapM_cons, evalArg, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
    rfl
  · cbv
  · exact .cons .erased (.cons .object .nil)

-- Exercise literal and variable void captures with and without assignments
-- around the receiver box. A promoted tag still works, but it takes an
-- extra allocation and must fall outside the store-preserving proof.
open Fir.Wasm.Concrete in
run_cmd do
  for viaLocal in [false, true] do
    let given := if viaLocal then variableInputs else inputs
    let params := if viaLocal then #[param s LCNF.ImpureType.void, param u u64Type] else owner.params
    let build := letDecl c objType (.pap `project given)
    let main := decl `main params objType (.code <| .let boxDecl (.let build code))
    for pad in [none, some trueInfo, some {trueInfo with cidx := maxImmediatePayload},
        some {trueInfo with cidx := maxImmediatePayload + 1}] do
      let apply := match pad with
        | none => (receiver false)
        | some info =>
          let first := letDecl y taggedType (.ctor info #[])
          let last := letDecl c taggedType (.ctor falseInfo #[])
          {(receiver false) with value := .code (.let first (.let freshBox (.let last (applyCode false))))}
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[target, apply, main]⟩
      unless (validateSupported prog).isOk && !closureFlowSafeProgram prog do
        throwError "the named example no longer separates validation from closure flow"
      for filter in [none, some (targets prog)] do
        let .ok sm := lowerWithClosureTargetFilter prog filter | throwError "lowering"
        let .ok adapted := FirTalos.adapt sm | throwError "adapter"
        let .ok hosts := resolveHosts sm | throwError "runtime resolution"
        let m := adapted.wasmModule
        let some index := m.findExport "main" | throwError "entry"
        let some fn := m.funcs[index - m.imports.length]? | throwError "main body"
        let .localGet src :: .call _ :: .localSet dst :: .const 0 :: .localGet arg :: _ :=
            fn.body | throwError "expected canonical erased capture"
        unless src == (if viaLocal then 1 else 0) && dst == params.size && arg == dst do
          throwError "wrong scalar or capture slot"
        let some id := FirTalos.callIndex? sm (.declaration `apply) | throwError "receiver call"
        let some recv := m.funcs[id - m.imports.length]? | throwError "receiver body"
        let some box := FirTalos.callIndex? sm (.runtime (.box .uint64 .tobject))
          | throwError "box index"
        let pre := if pad.isSome then 2 else 0
        let .localGet 0 :: .call b :: .localSet out :: tail :=
            recv.body.drop pre | throwError "receiver box"
        unless b == box do throwError "unexpected receiver import"
        let bound := recv.numParams + recv.locals.length
        let left := recv.body.take pre
        let right := tail.take pre
        let bytes := pad.elim 0 constructorAllocationBytes
        unless immediateWrites sm bound 1 0 left == (bytes == 0) &&
            immediateWrites sm bound 1 out right do throwError "immediate assignment classification"
        if pad.isSome then
          let [.call _, .localSet k] := right | throwError "post-box assignment"
          if immediateWrites sm bound k out right || immediateWrites sm bound 1 k right ||
              immediateWrites sm k 1 out right then throwError "unprotected write"
        let init := initialStore sm m
        let allocated := 2 * boxScalarAllocationBytes + bytes +
          (ClosureLayout.ofCaptures #[.erased, .tobject]).allocationBytes
        for n in ([0, 7, UInt64.ofNat (UInt64.size - 1)] : List UInt64) do
          let argv := if viaLocal then #[Value.erased, .scalar (.uint64 n)] else #[.scalar (.uint64 n)]
          let .done obs := runProgram 24 rejectExternals prog `main argv | throwError "source timeout"
          unless obs.outcome == .returned (.object (.heap 0)) do throwError "wrong source result"
          let stack := if viaLocal then [Wasm.Value.i64 n, .i32 0, .i64 99] else [.i64 n, .i64 99]
          let .Success [.i32 result, .i64 99] st :=
              Wasm.run 128 m index init stack hosts.env
            | throwError "target failed or changed the stack suffix"
          unless st.host.runtime.heap.heapCursor == init.host.runtime.heap.heapCursor + allocated do
            throwError "unexpected allocation in the receiver"
          let some snap := st.host.closureApplication? | throwError "missing closure"
          let #[.word32 zero, .word32 arg] := snap.captures | throwError "capture lanes"
          let .ok (.uint64 value) := readBoxedScalar st.host.runtime.heap
              .uint64 (Word32.ofUInt32 result) | throwError "bad result box"
          unless value == n && snap.function == `project && zero == Word32.zero &&
              snap.captureKinds == #[.erased, .tobject] && arg == Word32.ofUInt32 result &&
              st.host.failure?.isNone do throwError "wrong value, target or capture row"

-- Replay the host operations independently. Padding moves the closure's
-- numeric ID. Both the host replay and actual module must keep its identity.
open Fir.Wasm.Concrete in
run_cmd do
  for shared in [false, true] do
    let earlier := { target with name := `unused }
    let main := mainDecl shared
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[earlier, target, receiver false, main]⟩
    let .ok full := lowerSupported prog | throwError "ordinary lowering"
    let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
      | throwError "filtered lowering"
    let mut ids := #[]
    for (sm, filtered) in [(full, false), (early, true)] do
      let .ok adapted := FirTalos.adapt sm | throwError "adapter"
      let .ok hosts := resolveHosts sm | throwError "hosts"
      let m := adapted.wasmModule
      let some index := m.findExport "main" | throwError "entry"
      let init := initialStore sm m
      let .ok (first, ptr) := boxScalar init.host.runtime.heap (.uint64 7)
        | throwError "caller allocation"
      -- Check the two numeric shapes used in PrefixDispatch independently
      -- of the physical replay. Resolve all calls afresh after filtering.
      let subset := prog.decls.filter fun d => (targets prog).contains d.name
      let here := {ctx direct 0 with program := prog, closureCandidates? := if filtered then some subset else none}
      let caller := {here with localKinds := [(u,.uint64), (p,.tobject), (c,.object), (r,.object)]}
      let .ok (raw, kinds) := compileArgs caller inputs | throwError "raw capture row"
      let .ok (partialCode, row) := compilePartialArguments caller target inputs
        | throwError "partial row"
      let some call := FirTalos.callIndex? sm (.declaration `apply) | throwError "receiver index"
      let some box := FirTalos.callIndex? sm (.runtime (.box .uint64 .tobject))
        | throwError "box index"
      let some fn := m.funcs[index - m.imports.length]? | throwError "caller"
      let .localGet 0 :: .call b :: .localSet 1 :: .const 0 :: .localGet 1 ::
          .call alloc :: .localSet 2 :: tail := fn.body | throwError "allocation prefix"
      let some imp := sm.imports[alloc]? | throwError "PAP import"
      let .runtime (.partialApply `project 3 2 fields result) := imp.key | throwError "wrong PAP"
      unless b == box && raw == partialCode && kinds == row && row == fields &&
          fields == #[.erased, .tobject] do throwError "wrong capture row or box import"
      let args ← if shared then do
          let .localGet 2 :: .call inc :: args := tail | throwError "retain code"
          unless FirTalos.callIndex? sm (.runtime (.inc 1 false)) == some inc do
            throwError "wrong retain import"
          pure args
        else pure tail
      let .localGet 0 :: .localGet 2 :: .call id :: _ := args | throwError "named arguments"
      unless id == call && call >= m.imports.length do throwError "wrong receiver index"
      let some sf := sm.functions.find? (·.name == `apply) | throwError "symbolic receiver"
      let some recv := m.funcs[call - m.imports.length]? | throwError "receiver"
      let .localGet 0 :: .call b :: .localSet dst :: .localGet 1 :: _ := recv.body
        | throwError "receiver prefix"
      let extra := [(z, AbiKind.object)]
      let row := (directSite 0).args
      unless dst == 2 && readsBoxInputs extra sf dst row &&
          !readsBoxInputs extra sf 1 row && !readsBoxInputs [] sf dst row &&
          !readsBoxInputs ((z, .tagged) :: extra) sf dst row do
        throwError "wrong box destination, parameter or shadowed binding"
      let dispatch := compileClosureDispatch here r j .object [.localGet z] #[.tobject]
      unless b == box && recv.numParams == 2 && (sf.body.drop 3).take dispatch.length == dispatch do
        throwError "receiver dispatch mismatch"
      let .Return [.i32 p] bound := partialApplyStep `project 3 2 fields result
          (replaceHeap init first) [.i32 0, .i32 ptr.value.toUInt32]
        | throwError "PAP allocation"
      let before ← if shared then do
          let .Return [] retained := incrementStep 1 false bound [.i32 p]
            | throwError "retain"
          pure retained
        else pure bound
      let .ok (last, fresh) := boxScalar before.host.runtime.heap (.uint64 7)
        | throwError "receiver allocation"
      let addr := Word32.ofUInt32 p
      let .ok header := readClosureHeader last addr | throwError "lost closure"
      unless before.host.closureDescriptors.lookup? header.aux3 == some fields do
        throwError "wrong descriptor"
      unless header.refCount == (if shared then 2 else 1) && fresh != ptr &&
          ClosureDispatchTable.lookup? sm.closureDispatch header.aux0 == some `project do throwError "wrong header"
      ids := ids.push header.aux0
      let .Return [.i32 1] matched := closureMatchesStep `project 3 2 (replaceHeap before last) [.i32 p]
        | throwError "dispatch miss"
      let .Success [.i32 result, .i64 99] st :=
          Wasm.run 192 m index init [.i64 7, .i64 99] hosts.env | throwError "execution"
      for finish in [matched, st] do
        let some snap := finish.host.closureApplication? | throwError "no call"
        let #[.word32 zero, .word32 arg] := snap.captures | throwError "wrong lane layout"
        let .Return [.i32 value] _ := closureProjStep `project 3 2 1
            (closureProjectionKind .object) finish [.i32 p] | throwError "projection failed"
        let heap := finish.host.runtime.heap
        let .ok child := heap.readLiveHeader ptr | throwError "lost captured box"
        unless snap.object == addr && snap.function == `project && snap.arity == 3 &&
            snap.captureKinds == fields && zero == Word32.zero && arg == ptr &&
            !(snap.project addr `project 3 2 1 .object).isOk && value == result &&
            result == ptr.value.toUInt32 && finish.host.failure?.isNone &&
            child.refCount == (if shared then 2 else 1) &&
            (heap.readLiveHeader addr).isOk == shared do
          throwError "wrong projection, descriptor or ownership"
    let #[a,b] := ids | throwError "missing module"
    unless a != b do throwError "control did not relocate closure"
    logInfo m!"named call shared={shared}, ordinary/filtered header IDs {a}/{b}"

-- The incoming argument occurs twice. Acquire the second reference
-- before allocating the closure. Both retained edges point to the same
-- cell and only an ordinary child gains references on a shared take.
open Fir.Wasm.Concrete in
run_cmd do
  let extra : FVarId := ⟨`extra⟩
  let second := letDecl extra LCNF.ImpureType.tobject (.box u64Type u)
  for mixed in [false, true] do
    -- The extra ordinary box must gain a reference even when both
    -- occurrences of the first address are persistent.
    let fixed := #[param x objType, param s LCNF.ImpureType.void, param y objType]
    let params := if mixed then fixed.push (param ⟨`fourth⟩ objType) else fixed
    let d := decl `project (params.push (param z objType)) objType (.code (.return y))
    let prefixArgs : Array (LCNF.Arg .impure) := #[.fvar p, .erased, .fvar p]
    let args := if mixed then prefixArgs.push (.fvar extra) else prefixArgs
    let pap := letDecl c objType (.pap `project args)
    for shared in [false, true] do
      let tail := LCNF.Code.let pap (passCode shared)
      let code := if mixed then LCNF.Code.let second tail else tail
      let main := decl `main #[param u u64Type, param p objType] objType
        (.code (.inc p 1 true false code))
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[d, receiver false, main]⟩
      let .ok full := lowerSupported prog | throwError "duplicate capture lowering"
      let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
        | throwError "duplicate capture filtered lowering"
      for sm in [full, early] do
        let .ok () := validateModule sm | throwError "invalid duplicate capture module"
        let .ok adapted := FirTalos.adapt sm | throwError "adapter"
        let .ok hosts := resolveHosts sm | throwError "hosts"
        let m := adapted.wasmModule
        let some index := m.findExport "main" | throwError "missing entry"
        let init := initialStore sm m
        let payload := (18446744073709551615 : UInt64)
        let (rt, ref) := alloc {} (.boxed u64Type (.scalar (.uint64 payload)))
        let .ok (heap, ptr) := boxScalar init.host.runtime.heap (.uint64 payload)
          | throwError "input allocation"
        for frozen in [false, true] do
          let v := Value.object ref
          let initial := if frozen then rt.markPersistent v else rt
          let .ok input := (if frozen then markPersistent heap ptr else .ok heap)
            | throwError "persistent argument"
          let .done obs := runProgram 24 rejectExternals prog `main #[.scalar (.uint64 7), v] initial
            | throwError "source exhausted"
          let some child := findCell? obs.heap 0 | throwError "missing source argument"
          if mixed then
            let some other := findCell? obs.heap 1 | throwError "missing second child"
            unless other.live && !other.persistent && other.rc == (if shared then 2 else 1) do
              throwError "wrong second source count"
          let some parent := findCell? obs.heap (if mixed then 2 else 1) | throwError "missing source closure"
          let expected : Nat := if frozen then 0 else if shared then 4 else 2
          unless obs.outcome == .returned v && child.live && child.persistent == frozen &&
              child.rc == expected && parent.live == shared && parent.rc == (if shared then 1 else 0) do
            throwError "wrong source ownership, shared={shared}, persistent={frozen}"
          let .Success [.i32 result, .i64 99] st := Wasm.run 256 m index (replaceHeap init input)
              [.i32 ptr.value.toUInt32, .i64 7, .i64 99] hosts.env
            | throwError "duplicate capture execution or stack suffix"
          let some snap := st.host.closureApplication? | throwError "missing snapshot"
          let finalHeap := st.host.runtime.heap
          let extraKind := if mixed then #[AbiKind.tobject] else #[]
          if mixed then
            let #[_, _, _, .word32 other] := snap.captures | throwError "missing ordinary capture"
            let .ok h := finalHeap.readLiveHeader other | throwError "missing other header"
            let .ok (.uint64 data) := readBoxedScalar finalHeap .uint64 other | throwError "other box"
            unless other != ptr && data == 7 && !h.persistent &&
                h.refCount == (if shared then 2 else 1) do
              throwError "ordinary count in mixed row"
          let #[.word32 left, .word32 zero, .word32 right] := snap.captures.extract 0 3
            | throwError "wrong capture count"
          let .ok hdr := finalHeap.readLiveHeader ptr | throwError "missing target argument"
          let .ok (.uint64 n) := readBoxedScalar finalHeap .uint64 ptr | throwError "unboxing"
          unless snap.function == `project && snap.arity == d.params.size && st.host.failure?.isNone &&
              snap.captures.size == args.size &&
              snap.captureKinds == #[.object, .erased, .object] ++ extraKind &&
              left == ptr && right == ptr && zero == Word32.zero && result == ptr.value.toUInt32 &&
              n == payload && hdr.refCount.toNat == expected && hdr.persistent == frozen do
            throwError "wrong duplicate capture, shared={shared}, persistent={frozen}"
          match finalHeap.readLiveHeader snap.object with
          | .ok header => unless shared && header.refCount == 1 do throwError "shared parent count"
          | .error (.deadObject _) => if shared then throwError "dead shared parent"
          | _ => throwError "closure header"

-- Two distinct captures straddle an erased slot. Loading either the first
-- capture or the receiver's new box instead of the last must change the result.
open Fir.Wasm.Concrete in
run_cmd do
  let v : FVarId := ⟨`v⟩
  let d := decl `project #[param x objType, param s LCNF.ImpureType.void,
      param y objType, param z objType] objType (.code (.return y))
  let second := letDecl y LCNF.ImpureType.tobject (.box u64Type v)
  let pap := letDecl c objType (.pap `project #[.fvar p, .erased, .fvar y])
  for shared in [false, true] do
    let tail := passCode shared
    let main := decl `main #[param u u64Type, param v u64Type] objType (.code <|
      .let boxDecl <| .let second <| .let pap tail)
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[d, receiver false, main]⟩
    let .ok full := lowerSupported prog | throwError "ordinary lowering"
    let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
      | throwError "filtered lowering"
    for sm in [full, early] do
      let .ok adapted := FirTalos.adapt sm | throwError "adapter"
      let .ok hosts := resolveHosts sm | throwError "hosts"
      let m := adapted.wasmModule
      let some index := m.findExport "main" | throwError "missing entry"
      for (a,b) in ([(0, 7), (18446744073709551615, 0)] : List (UInt64 × UInt64)) do
        let .done obs := runProgram 24 rejectExternals prog `main
            #[.scalar (.uint64 a), .scalar (.uint64 b)] | throwError "source exhausted"
        unless obs.outcome == .returned (.object (.heap 1)) do throwError "source capture order"
        let .Success [.i32 result, .i64 99] st := Wasm.run 256 m index (initialStore sm m)
            [.i64 b, .i64 a, .i64 99] hosts.env | throwError "execution or caller suffix"
        let some snap := st.host.closureApplication? | throwError "no call"
        let #[.word32 left, .word32 zero, .word32 right] := snap.captures
          | throwError "wrong capture count"
        let heap := st.host.runtime.heap
        unless snap.function == `project && snap.arity == 4 && st.host.failure?.isNone &&
            snap.captureKinds == #[.tobject, .erased, .tobject] &&
            zero == Word32.zero && left != right && right.value.toUInt32 == result &&
            (heap.readLiveHeader snap.object).isOk == shared do
          throwError "wrong capture order, ownership or result"
        for (ptr, expected) in [(left, a), (right, b)] do
          let .ok (.uint64 n) := readBoxedScalar heap .uint64 ptr | throwError "missing box"
          let .ok child := heap.readLiveHeader ptr | throwError "lost box"
          unless n == expected && child.refCount == (if shared then 2 else 1) do
            throwError "wrong payload or child reference count"

-- A zero-length prefix emits no loads. An erased-only prefix emits
-- a constant and owns no child. Both callbacks return the supplied box.
open Fir.Wasm.Concrete in
run_cmd do
  for erased in [false, true] do
    let args : Array (LCNF.Arg .impure) := if erased then #[.erased] else #[]
    let params := if erased then #[param x LCNF.ImpureType.void] else #[]
    let d := decl `project (params.push (param z objType)) objType (.code (.return z))
    let expected : Array AbiKind := if erased then #[.erased] else #[]
    let emitted := compileFixedClosureFields j d (args.size + 1) args.size (expected.push .object)
    unless emitted == (if erased then [.i32Const .erased 0] else []) do
      throwError "unexpected projection for an empty or erased prefix"
    let pap := letDecl c objType (.pap `project args)
    for shared in [false, true] do
      let tail := passCode shared
      let main := { owner with value := .code (.let pap tail) }
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[d, receiver false, main]⟩
      let .done obs := runProgram 24 rejectExternals prog `main #[.scalar (.uint64 19)]
        | throwError "source exhausted"
      unless obs.outcome == .returned (.object (.heap 1)) do throwError "source supplied box"
      let .ok full := lowerSupported prog | throwError "ordinary lowering"
      let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
        | throwError "filtered lowering"
      for sm in [full, early] do
        let .ok adapted := FirTalos.adapt sm | throwError "adapter"
        let .ok hosts := resolveHosts sm | throwError "hosts"
        let m := adapted.wasmModule
        let some index := m.findExport "main" | throwError "entry"
        let init := initialStore sm m
        let .Success [.i32 result, .i64 99] st :=
            Wasm.run 192 m index init [.i64 19, .i64 99] hosts.env
          | throwError "empty or erased invocation"
        let some snap := st.host.closureApplication? | throwError "no call"
        let heap := st.host.runtime.heap
        let .ok (.uint64 n) := readBoxedScalar heap .uint64 (Word32.ofUInt32 result)
          | throwError "lost supplied box"
        let .ok parent := Header.read heap.memory snap.object | throwError "missing parent"
        let .ok child := heap.readLiveHeader (Word32.ofUInt32 result) | throwError "lost box"
        let next := init.host.runtime.heap.heapCursor + (ClosureLayout.ofCaptures expected).allocationBytes
        unless snap.object.value == init.host.runtime.heap.heapCursor &&
            (Word32.ofUInt32 result).value == next && heap.heapCursor == next + boxScalarAllocationBytes &&
            parent.refCount == (if shared then 1 else 0) && child.refCount == 1 do
          throwError "wrong allocation extent or reference count"
        unless n == 19 && snap.function == `project && snap.arity == args.size + 1 &&
            snap.captureKinds == expected && snap.captures.size == args.size &&
            (heap.readLiveHeader snap.object).isOk == shared && st.host.failure?.isNone do
          throwError "wrong prefix, result or ownership"
        if erased then
          let #[.word32 zero] := snap.captures | throwError "erased lane"
          unless zero == Word32.zero do throwError "nonzero erased word"

-- Supply an erased argument between two reads of the same new local.
-- The previous fixture has an erased capture. This one has no captures.
open Fir.Wasm.Concrete in
run_cmd do
  let args : Array (LCNF.Arg .impure) := #[.fvar z, .erased, .fvar z]
  let d := decl `project #[param x objType, param y LCNF.ImpureType.void, param z objType]
    objType (.code (.return z))
  let call := letDecl r objType (.fvar j args)
  let recv := { (receiver false) with value := .code (.let freshBox (.let call (.return r))) }
  let pap := letDecl c objType (.pap `project #[])
  let main := {owner with value := .code (.let pap code)}
  let prog : Fir.LeanIR.ImpureProgram := ⟨#[d, recv, main]⟩
  let .done obs := runProgram 24 rejectExternals prog `main #[.scalar (.uint64 31)]
    | throwError "source exhausted"
  unless obs.outcome == .returned (.object (.heap 1)) do throwError "source mixed row"
  let .ok full := lowerSupported prog | throwError "ordinary lowering"
  let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
    | throwError "filtered lowering"
  for sm in [full, early] do
    let .ok adapted := FirTalos.adapt sm | throwError "adapter"
    let .ok hosts := resolveHosts sm | throwError "hosts"
    let m := adapted.wasmModule
    let some index := m.findExport "main" | throwError "entry"
    let some sf := sm.functions.find? (·.name == `apply) | throwError "receiver"
    let some id := FirTalos.findFunctionTarget? sm `apply | throwError "missing receiver"
    let some f := m.funcs[id - m.imports.length]? | throwError "receiver index"
    let .localGet 0 :: .call _ :: .localSet dst :: _ := f.body | throwError "box prefix"
    let .ok (ops, _) := compileArgs {ctx direct 0 with program := prog} args | throwError "mixed row"
    let .ok [Wasm.Instruction.localGet first, .const 0, .localGet last] :=
        FirTalos.instructions sm sf [] ops | throwError "mixed operand instructions"
    unless readsBoxInputs [(z, .object)] sf dst args && first == dst && last == dst do
      throwError "misaligned repeated box"
    let .Success [.i32 result, .i64 99] st :=
        Wasm.run 192 m index (initialStore sm m) [.i64 31, .i64 99] hosts.env
      | throwError "mixed invocation or caller suffix"
    let .ok (.uint64 n) := readBoxedScalar st.host.runtime.heap .uint64 (Word32.ofUInt32 result)
      | throwError "missing result"
    let some snap := st.host.closureApplication? | throwError "no application"
    unless n == 31 && snap.function == `project && snap.arity == 3 &&
        snap.captures.isEmpty && st.host.failure?.isNone do
      throwError "wrong mixed callback or result"

-- A hand-built callback. The broad parameter carries a tagged value through
-- a precise result annotation. Compatibility alone cannot prove a heap result.
example : SemanticValueAtAbi .tobject (.object (.tagged 1)) ∧
    ¬ SemanticValueAtAbi .object (.object (.tagged 1)) :=
  ⟨.tobject _, fun h => by cases h⟩

run_cmd do
  let wrap := letDecl p taggedType (.ctor trueInfo #[])
  let main := {owner with value := .code (.let wrap (.let makePap code))}
  let cb := decl `project #[param x LCNF.ImpureType.void, param y LCNF.ImpureType.tobject,
    param z objType] objType (.code (.return y))
  let prog : Fir.LeanIR.ImpureProgram := ⟨#[cb, receiver false, main]⟩
  let .done obs := runProgram 24 rejectExternals prog `main #[.scalar (.uint64 7)]
    | throwError "source timeout"
  unless obs.outcome == .returned (.object (.tagged 1)) do throwError "source tag"
  let .ok full := lowerSupported prog | throwError "ordinary lowering"
  let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
    | throwError "filtered lowering"
  let .ok (late, _) := Emit.ClosureDispatch.pruneClosedProgram prog full
    | throwError "late pruning"
  for sm in [full, early, late] do
    let some sf := sm.functions.find? (·.name == `project) | throwError "missing callback"
    unless sf.params.map Prod.snd == #[.erased, .tobject, .object] &&
        sf.results == #[.object] do throwError "unexpected callback kinds"
    let .ok adapted := FirTalos.adapt sm | throwError "adapter"
    let .ok hosts := resolveHosts sm | throwError "hosts"
    let m := adapted.wasmModule
    let some index := m.findExport "main" | throwError "entry"
    let .Success [.i32 bits, .i64 99] st :=
        Wasm.run 192 m index (initialStore sm m) [.i64 7, .i64 99] hosts.env
      | throwError "execution"
    unless bits == 3 && st.host.failure?.isNone do throwError "expected encoded tag"

-- Same Wasm lane, incompatible FIR kinds. Exercise the raw lowering and
-- assert which check actually rejects each return.
run_cmd do
  for (ty, kind) in [(u8Type, AbiKind.uint8), (LCNF.ImpureType.void, .erased)] do
    let d := decl `main #[param x ty] objType (.code (.return x))
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[d]⟩
    let .ok sm := lower prog | throwError "raw lowering"
    let .error (.invalidModule (.stackMismatch name [.object] [actual])) :=
        FirTalos.adapt sm | throwError "expected incompatible result"
    unless name == `main && actual == kind do throwError "wrong rejected binder"

-- Return a live local held only by the caller. The projected box, closure
-- and receiver's new box all have different addresses from the survivor.
open Fir.Wasm.Concrete in
run_cmd do
  let v : FVarId := ⟨`v⟩
  let keep := letDecl y LCNF.ImpureType.tobject (.box u64Type v)
  for (ty, kind) in [(objType, AbiKind.object), (LCNF.ImpureType.tobject, .tobject),
      (taggedType, .tagged)] do
    let closure := letDecl c ty (.pap `project inputs)
    for shared in [false, true] do
      let call := LCNF.Code.let invoke (.return y)
      let tail := if shared then LCNF.Code.inc c 1 false false call else call
      let main := decl `main #[param u u64Type, param v u64Type] objType (.code <|
        .let keep <| .let boxDecl <| .let closure tail)
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[target, receiver false, main]⟩
      let .ok full := lowerSupported prog | throwError "ordinary lowering"
      let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
        | throwError "filtered lowering"
      let .ok (late, _) := Emit.ClosureDispatch.pruneClosedProgram prog full
        | throwError "late pruning"
      for (a,b) in ([(0, 7), (18446744073709551615, 0)] : List (UInt64 × UInt64)) do
        let .done obs := runProgram 24 rejectExternals prog `main
            #[.scalar (.uint64 a), .scalar (.uint64 b)] | throwError "source timeout"
        let some parent := findCell? obs.heap 2 | throwError "missing closure"
        unless obs.outcome == .returned (.object (.heap 0)) && parent.live == shared &&
            parent.rc == (if shared then 1 else 0) do throwError "source caller or ownership"
        for sm in [full, early, late] do
          let some row := sm.functions.find? (·.name == `main) | throwError "no caller"
          unless findLocalKind? row.locals.toList c == some kind &&
              (FirTalos.callIndex? sm (.runtime (.partialApply `project 3 2 #[.erased,.tobject] kind))).isSome do
            throwError "unexpected closure local or host annotation"
          let .ok adapted := FirTalos.adapt sm | throwError "adapter"
          let .ok hosts := resolveHosts sm | throwError "hosts"
          let m := adapted.wasmModule
          let some index := m.findExport "main" | throwError "entry"
          let .Success [.i32 result, .i64 99] st := Wasm.run 256 m index (initialStore sm m)
              [.i64 b, .i64 a, .i64 99] hosts.env | throwError "execution or caller suffix"
          let some snap := st.host.closureApplication? | throwError "no application"
          let #[.word32 zero, .word32 arg] := snap.captures | throwError "wrong lanes"
          let heap := st.host.runtime.heap
          let ptr := Word32.ofUInt32 result
          let .ok header := heap.readLiveHeader ptr | throwError "lost caller local"
          unless ptr != arg && ptr != snap.object && header.refCount == 1 &&
              snap.function == `project && zero == Word32.zero && st.host.failure?.isNone &&
              (heap.readLiveHeader snap.object).isOk == shared do throwError "wrong caller or take"
          for (address, expected) in [(ptr, b), (arg, a)] do
            let .ok (.uint64 n) := readBoxedScalar heap .uint64 address | throwError "missing box"
            unless n == expected do throwError "wrong payload"

-- Both boxes hold 19. Check the pointer as well as the payload. The
-- supported program returns either the callback result or the box that
-- survived in the receiver. Rebinding z overwrites the latter. Rebinding
-- j instead collides with a formal and the adapter rejects the module.
open Fir.Wasm.Concrete in
run_cmd do
  for (dst, result) in [(r,r), (r,z), (z,z), (j,j)] do
    let b := letDecl dst objType (.fvar j #[.fvar z])
    let recv := { (receiver false) with value := .code (.let freshBox (.let b (.return result))) }
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[target, recv, owner]⟩
    let fresh := dst == r && result == z
    let .done obs := runProgram 32 rejectExternals prog `main #[.scalar (.uint64 19)]
      | throwError "receiver source exhausted"
    unless obs.outcome == .returned (.object (.heap (if fresh then 2 else 0))) do
      throwError "wrong source receiver local"
    if dst == r then
      unless (validateSupported prog).isOk do throwError "rejected distinct binder"
    else
      let .error (.unsupportedCode `apply) := validateSupported prog
        | throwError "expected source binder rejection"
    for filter in [none, some (targets prog)] do
      let .ok sm := lowerWithClosureTargetFilter prog filter | throwError "raw lowering"
      if dst == j then
        let .error (.invalidModule (.duplicateLocal `apply id)) := FirTalos.adapt sm
          | throwError "expected parameter collision"
        unless id == j do throwError "wrong duplicate local"
        continue
      let .ok adapted := FirTalos.adapt sm | throwError "receiver adapter"
      let .ok hosts := resolveHosts sm | throwError "receiver hosts"
      let m := adapted.wasmModule
      let some idx := m.findExport "main" | throwError "receiver export"
      let init := initialStore sm m
      let .Success [.i32 bits, .i64 99] st :=
          Wasm.run 192 m idx init [.i64 19, .i64 99] hosts.env
        | throwError "receiver did not return"
      let some snap := st.host.closureApplication? | throwError "missing receiver dispatch"
      let #[.word32 _, .word32 captured] := snap.captures | throwError "capture row"
      let addr := Word32.ofUInt32 bits
      let supplied := snap.object.value + (ClosureLayout.ofCaptures snap.captureKinds).allocationBytes
      let .ok (.uint64 n) := readBoxedScalar st.host.runtime.heap .uint64 addr
        | throwError "missing receiver box"
      unless n == 19 && st.host.failure?.isNone && captured.value != supplied &&
          addr.value == (if fresh then supplied else captured.value) do
        throwError "wrong receiver address or payload"

-- USize and UInt64 share a lane. Swap their positions at the named
-- call and return the USize after the callback. The box must still
-- read the UInt64 argument, which has a different bit pattern.
open Fir.Wasm.Concrete in
run_cmd do
  let recv := decl `apply #[param s usizeType, param j objType, param x u64Type]
    usizeType (.code (.let freshBox (.let applyDecl (.return s))))
  let call := letDecl r usizeType (.fap `apply #[.fvar s, .fvar c, .fvar u])
  let main := decl `main #[param u u64Type, param s usizeType] usizeType
    (.code (.let boxDecl (.let makePap (.let call (.return r)))))
  let prog : Fir.LeanIR.ImpureProgram := ⟨#[target, recv, main]⟩
  let .ok _ := validateSupported prog | throwError "mixed i64 validation"
  let size : UInt64 := 0xfedcba9876543210
  let .done obs := runProgram 32 rejectExternals prog `main #[.scalar (.uint64 19), .usize size]
    | throwError "mixed i64 source"
  unless obs.outcome == .returned (.usize size) do throwError "wrong source lane"
  for filter in [none, some (targets prog)] do
    let .ok sm := lowerWithClosureTargetFilter prog filter | throwError "mixed i64 lowering"
    let .ok adapted := FirTalos.adapt sm | throwError "mixed i64 adaptation"
    let .ok hosts := resolveHosts sm | throwError "mixed i64 hosts"
    let m := adapted.wasmModule
    let some idx := m.findExport "main" | throwError "mixed i64 export"
    let .Success [.i64 result, .i32 42] st :=
        Wasm.run 192 m idx (initialStore sm m) [.i64 size, .i64 19, .i32 42] hosts.env
      | throwError "mixed i64 target"
    unless result == size do throwError "wrong target lane"
    let some snap := st.host.closureApplication? | throwError "missing mixed i64 dispatch"
    let fresh := snap.object.value + (ClosureLayout.ofCaptures snap.captureKinds).allocationBytes
    let .ok (.uint64 payload) := readBoxedScalar st.host.runtime.heap .uint64
        (Word32.ofUInt32 (UInt32.ofNat fresh)) | throwError "mixed i64 box"
    unless payload == 19 && st.host.failure?.isNone do throwError "wrong boxed argument"

-- A raw receiver may try to write the box into the closure parameter
-- or scalar input. Neither is a supported fresh binder. Distinguish
-- source rejection from the adapter's check on the full local table.
run_cmd do
  for id in [j,x] do
    let bx := letDecl id LCNF.ImpureType.tobject (.box u64Type x)
    let recv := { (receiver false) with value := .code (.let bx (.return id)) }
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[target, recv, owner]⟩
    let .error (.unsupportedCode `apply) := validateSupported prog
      | throwError "expected box binder rejection"
    for filter in [none, some (targets prog)] do
      let .ok sm := lowerWithClosureTargetFilter prog filter | throwError "box binder lowering"
      let .error (.invalidModule (.duplicateLocal `apply duplicate)) := FirTalos.adapt sm
        | throwError "expected box parameter collision"
      unless duplicate == id do throwError "wrong box parameter"

end PapSourceTest
