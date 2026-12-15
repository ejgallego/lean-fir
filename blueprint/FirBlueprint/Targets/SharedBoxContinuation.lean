import FirBlueprint.Targets.SharedBox
import Fir.Wasm.Concrete.ClosureProjectionCorrectness
import FirBlueprint.Targets.ScheduledHeader
import FirBlueprint.Targets.InputAllocation
import FirBlueprint.Targets.CoreFragmentPreservation
import Fir.LeanIR.InterpreterExamples

/-! Extend `SharedBox` beyond `takeClosureApplication` to an actual saved
`Frame.bind` continuation that releases the remaining closure reference (`dec c 1`)
and still reads the returned heap capture (`unbox r`).

In the post-release state, the saved caller environment binds both:
- `c ↦ .object (.heap 1)`, a dead local still mapped in the witness and
  physically representable at `.object` and `.tobject`, yet rejected by
  `readLiveHeader`, `closureMatches`, `closureMatchesStep`,
  `decrementReference`, and `readBoxedScalar` with `.deadObject`; and
- `r ↦ .object (.heap 0)`, the actual boxed `UInt64` heap capture whose
  reference count moved `1 → 2` on shared take and `2 → 1` on closure release,
  and which remains live and readable via `readBoxedScalar` / `unbox`.

No blanket saved-local liveness or blanket readiness predicate is assumed. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets.SharedBox.Continuation

private def bVar : FVarId := ⟨`b⟩
private def ty : Expr := LCNF.ImpureType.tobject

private def boxCell (v : UInt64) (n : Nat) : HeapCell :=
  { semanticBoxCell (.uint64 v) with rc := n }

private def parent (n : Nat) : HeapCell :=
  { semanticClosureCell `project 2 #[.object (.heap 0)] with rc := n }

private def deadParent : HeapCell :=
  { parent 0 with live := false }

/-- Post-release source runtime after `dec c 1`: the closure at location `1` is
dead (`rc = 0, live = false`), while its captured box at location `0` was
recursively decremented from `2` to `1` and remains live. -/
def releasedCells (v : UInt64) : RuntimeState :=
  { heap := [(1, deadParent), (0, boxCell v 1)], nextLocation := 2 }

/-- Callee returning its captured first parameter, parameterized by its unused
second parameter type so both the well-matched program (`tobject`) and the
live-matcher mismatch control (`uint64`) share the exact same source trace. -/
def projectDeclWith (p2Type : Expr) : LCNF.Decl .impure :=
  decl `project #[param x ty, param y p2Type] ty (.code (.return x))

abbrev projectDecl : LCNF.Decl .impure := projectDeclWith ty
abbrev mismatchedProjectDecl : LCNF.Decl .impure := projectDeclWith u64Type

/-- Saved caller continuation executed after `project` returns `r`:
releases the remaining owner of `c` and then unboxes `r`. -/
def continuation : LCNF.Code .impure :=
  .dec c 1 true false none <|
  .let (letDecl s u64Type (.unbox r)) <|
  .return s

/-- Remaining continuation immediately after `dec c 1`. -/
def afterReleaseCode : LCNF.Code .impure :=
  .let (letDecl s u64Type (.unbox r)) (.return s)

/-- Entry body: box `u`, capture the real heap box in `project`, share the
closure (`inc c 1`), apply it across a saved `.bind` continuation, release `c`,
and unbox the returned box `r`. -/
def mainBody : LCNF.Code .impure :=
  .let (letDecl bVar ty (.box u64Type u)) <|
  .let (letDecl c ty (.pap `project #[.fvar bVar])) <|
  .inc c 1 true false <|
  .let (letDecl r ty (.fvar c #[.fvar p])) <|
  continuation

def mainDecl : LCNF.Decl .impure :=
  decl `main #[param u u64Type, param p ty] u64Type (.code mainBody)

def programWith (p2Type : Expr) : Fir.LeanIR.ImpureProgram :=
  ⟨#[projectDeclWith p2Type, mainDecl]⟩

abbrev program : Fir.LeanIR.ImpureProgram := programWith ty
abbrev mismatchedProgram : Fir.LeanIR.ImpureProgram := programWith u64Type

def paramsEnv (v : UInt64) (arg : Value) : Env :=
  bind (bind [] u (.scalar (.uint64 v))) p arg

def boxedEnv (v : UInt64) (arg : Value) : Env :=
  bind (paramsEnv v arg) bVar (.object (.heap 0))

def callerEnv (v : UInt64) (arg : Value) : Env :=
  bind (boxedEnv v arg) c (.object (.heap 1))

def calleeEnv (arg : Value) : Env :=
  bind (bind [] x (.object (.heap 0))) y arg

def resumedEnv (v : UInt64) (arg : Value) : Env :=
  bind (callerEnv v arg) r (.object (.heap 0))

def savedFrame (v : UInt64) (arg : Value) : Frame :=
  .bind r continuation (callerEnv v arg) []

def startWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  initialState (programWith p2Type) `main #[.scalar (.uint64 v), arg]

abbrev start (v : UInt64) (arg : Value) : MachineState := startWith ty v arg

def atMainWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type, control := .code mainBody, env := paramsEnv v arg }

def atPapWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .code <|
      .let (letDecl c ty (.pap `project #[.fvar bVar])) <|
      .inc c 1 true false <|
      .let (letDecl r ty (.fvar c #[.fvar p])) continuation
    env := boxedEnv v arg
    runtime := semanticBoxResult {} (.uint64 v) }

def atIncWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .code <|
      .inc c 1 true false <|
      .let (letDecl r ty (.fvar c #[.fvar p])) continuation
    env := callerEnv v arg
    runtime := cells v 1 1 }

def atApplyWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .code <| .let (letDecl r ty (.fvar c #[.fvar p])) continuation
    env := callerEnv v arg
    runtime := cells v 2 1 }

def pendingWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .invokeValue (.object (.heap 1)) #[arg]
    env := callerEnv v arg
    frames := [savedFrame v arg]
    runtime := cells v 2 1 }

def insideWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .code (.return x)
    env := calleeEnv arg
    frames := [savedFrame v arg]
    runtime := cells v 1 2 }

def yieldedBoxWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { insideWith p2Type v arg with control := .yielded (.object (.heap 0)) }

def resumedWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .code continuation
    env := resumedEnv v arg
    runtime := cells v 1 2 }

def afterReleaseWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .code afterReleaseCode
    env := resumedEnv v arg
    runtime := releasedCells v }

abbrev afterRelease (v : UInt64) (arg : Value) : MachineState := afterReleaseWith ty v arg

def atReturnWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { program := programWith p2Type
    control := .code (.return s)
    env := bind (resumedEnv v arg) s (.scalar (.uint64 v))
    runtime := releasedCells v }

def finishedWith (p2Type : Expr) (v : UInt64) (arg : Value) : MachineState :=
  { atReturnWith p2Type v arg with control := .yielded (.scalar (.uint64 v)) }

abbrev finished (v : UInt64) (arg : Value) : MachineState := finishedWith ty v arg

/-- Releasing the remaining closure owner (`rc = 1`) kills location `1` and
recursively decrements its captured box at location `0` from `2` to `1`. -/
theorem source_release (v : UInt64) :
    Fir.LeanIR.Impure.decValue (cells v 1 2) (.object (.heap 1)) 1 true =
      .ok (releasedCells v) := by
  rfl

/-- The captured `UInt64` box at location `0` remains live and unboxable after
the closure at location `1` is released. -/
theorem source_unbox_after_release (v : UInt64) :
    Fir.LeanIR.Impure.unbox (releasedCells v) u64Type (.object (.heap 0)) =
      .ok (.scalar (.uint64 v)) := by
  rfl

private theorem box_u64_eq (v : UInt64) :
    Fir.LeanIR.Impure.box ({} : RuntimeState) u64Type (.scalar (.uint64 v)) =
      .ok (semanticBoxResult {} (.uint64 v), .object (.heap 0)) := by
  exact semanticBox_heap_eq_of_tagged_disallowed {} (.uint64 v) rfl

private theorem coreStep_startWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (startWith p2Type v arg) = .next (atMainWith p2Type v arg) := by
  rfl

private theorem coreStep_atMainWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (atMainWith p2Type v arg) = .next (atPapWith p2Type v arg) := by
  have hLook : lookup (paramsEnv v arg) u = some (.scalar (.uint64 v)) := rfl
  simp only [coreStep, atMainWith, atPapWith, mainBody, evalLetValue, lookupValue, hLook,
    letDecl, box_u64_eq, Bind.bind, Except.bind]
  rfl

private theorem coreStep_atPapWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (atPapWith p2Type v arg) = .next (atIncWith p2Type v arg) := by
  have hArgs : evalArgs (boxedEnv v arg) #[.fvar bVar] = .ok #[.object (.heap 0)] := by
    simp [evalArgs, evalArg,
      show lookup (boxedEnv v arg) bVar = some (.object (.heap 0)) from rfl]
  have hDecl : (programWith p2Type).findDecl? `project = some (projectDeclWith p2Type) := rfl
  simp only [coreStep, atPapWith, atIncWith, evalLetValue, hArgs, hDecl, letDecl,
    projectDeclWith, decl, Bind.bind, Except.bind]
  rfl

private theorem coreStep_atIncWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (atIncWith p2Type v arg) = .next (atApplyWith p2Type v arg) := by
  rfl

private theorem coreStep_atApplyWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (atApplyWith p2Type v arg) = .next (pendingWith p2Type v arg) := by
  have hLookC : lookup (callerEnv v arg) c = some (.object (.heap 1)) := rfl
  have hArgs : evalArgs (callerEnv v arg) #[.fvar p] = .ok #[arg] := by
    simp [evalArgs, evalArg,
      show lookup (callerEnv v arg) p = some arg from rfl]
  simp only [coreStep, atApplyWith, pendingWith, evalLetValue, lookupValue, hLookC, hArgs,
    pushBindFrame, savedFrame, letDecl, Bind.bind, Except.bind]
  rfl

private theorem coreStep_pendingWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (pendingWith p2Type v arg) = .next (insideWith p2Type v arg) := by
  rfl

private theorem coreStep_insideWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (insideWith p2Type v arg) = .next (yieldedBoxWith p2Type v arg) := by
  rfl

private theorem coreStep_yieldedBoxWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (yieldedBoxWith p2Type v arg) = .next (resumedWith p2Type v arg) := by
  rfl

private theorem coreStep_resumedWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (resumedWith p2Type v arg) = .next (afterReleaseWith p2Type v arg) := by
  rfl

private theorem coreStep_afterReleaseWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (afterReleaseWith p2Type v arg) = .next (atReturnWith p2Type v arg) := by
  rfl

private theorem coreStep_atReturnWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (atReturnWith p2Type v arg) = .next (finishedWith p2Type v arg) := by
  rfl

theorem coreStep_finishedWith (p2Type : Expr) (v : UInt64) (arg : Value) :
    coreStep (finishedWith p2Type v arg) =
      .done (ReturnedObservation (releasedCells v) (.scalar (.uint64 v))) := by
  rfl

/-- Exact 11-step source execution for arbitrary second-parameter type `p2Type`,
arbitrary `v : UInt64`, arbitrary second argument `arg : Value`, and any
external implementation, passing through the saved `Frame.bind` continuation
(`resumedWith → afterReleaseWith → atReturnWith → finishedWith`). -/
theorem source_steps_with (p2Type : Expr) (externals : ExternalImpl) (v : UInt64) (arg : Value) :
    ExecSteps externals 11 (startWith p2Type v arg) (finishedWith p2Type v arg) ∧
    executeStep externals (finishedWith p2Type v arg) =
      .done (ReturnedObservation (releasedCells v) (.scalar (.uint64 v))) ∧
    ExecEvaluates externals (startWith p2Type v arg)
      (ReturnedObservation (releasedCells v) (.scalar (.uint64 v))) := by
  have stepOf {a b : MachineState} (h : coreStep a = .next b) :
      executeStep externals a = .next b := by
    simp [executeStep, h]
  have doneFinished :
      executeStep externals (finishedWith p2Type v arg) =
        .done (ReturnedObservation (releasedCells v) (.scalar (.uint64 v))) := by
    simp [executeStep, coreStep_finishedWith]
  have steps : ExecSteps externals 11 (startWith p2Type v arg) (finishedWith p2Type v arg) :=
    .step (stepOf (coreStep_startWith p2Type v arg)) <|
    .step (stepOf (coreStep_atMainWith p2Type v arg)) <|
    .step (stepOf (coreStep_atPapWith p2Type v arg)) <|
    .step (stepOf (coreStep_atIncWith p2Type v arg)) <|
    .step (stepOf (coreStep_atApplyWith p2Type v arg)) <|
    .step (stepOf (coreStep_pendingWith p2Type v arg)) <|
    .step (stepOf (coreStep_insideWith p2Type v arg)) <|
    .step (stepOf (coreStep_yieldedBoxWith p2Type v arg)) <|
    .step (stepOf (coreStep_resumedWith p2Type v arg)) <|
    .step (stepOf (coreStep_afterReleaseWith p2Type v arg)) <|
    .step (stepOf (coreStep_atReturnWith p2Type v arg)) <|
    .refl (finishedWith p2Type v arg)
  exact ⟨steps, doneFinished, ⟨11, finishedWith p2Type v arg, steps, doneFinished⟩⟩

/-- Specialization of `source_steps_with` to the well-matched `program`. -/
theorem source_steps (externals : ExternalImpl) (v : UInt64) (arg : Value) :
    ExecSteps externals 11 (start v arg) (finished v arg) ∧
    executeStep externals (finished v arg) =
      .done (ReturnedObservation (releasedCells v) (.scalar (.uint64 v))) ∧
    ExecEvaluates externals (start v arg)
      (ReturnedObservation (releasedCells v) (.scalar (.uint64 v))) :=
  source_steps_with ty externals v arg

/-- Source-level separation in the saved continuation after `dec c 1`:
`c` is still bound to dead location `1` (every live operation on `c` faults with
`.deadObject 1`), whereas `r` is bound to live location `0` (`rc = 1`) and
unboxes to `.scalar (.uint64 v)`. Consequently, blanket liveness of saved caller
locals fails on this cleanly terminating continuation. -/
theorem afterRelease_dead_local_vs_live_read (v : UInt64) (arg : Value) :
    lookup (afterRelease v arg).env c = some (.object (.heap 1)) ∧
    findCell? (releasedCells v).heap 1 = some deadParent ∧
    deadParent.live = false ∧
    lookup (afterRelease v arg).env r = some (.object (.heap 0)) ∧
    findCell? (releasedCells v).heap 0 = some (boxCell v 1) ∧
    (boxCell v 1).live = true ∧
    (boxCell v 1).rc = 1 ∧
    Fir.LeanIR.Impure.takeClosureApplication (releasedCells v) 1 = .error (.deadObject 1) ∧
    Fir.LeanIR.Impure.decValue (releasedCells v) (.object (.heap 1)) 1 true =
      .error (.deadObject 1) ∧
    Fir.LeanIR.Impure.unbox (releasedCells v) u64Type (.object (.heap 1)) =
      .error (.deadObject 1) ∧
    Fir.LeanIR.Impure.unbox (releasedCells v) u64Type (.object (.heap 0)) =
      .ok (.scalar (.uint64 v)) ∧
    ¬ (∀ x loc,
        lookup (afterRelease v arg).env x = some (.object (.heap loc)) →
          ∃ cell, findCell? (releasedCells v).heap loc = some cell ∧ cell.live = true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro hAll
  obtain ⟨cell, found, live⟩ := hAll c 1 rfl
  have eq : cell = deadParent := Option.some.inj (found.symm.trans rfl)
  subst cell
  cases live

private theorem liveHeapRel_boxed_header
    {state : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location} {addr : Word32} {v : UInt64} {n : Nat}
    (related : LiveHeapRel state w rt)
    (mapped : w.locations.lookup? loc = some addr)
    (found : findCell? rt.heap loc = some (boxCell v n)) :
    w.descriptors.lookup? addr = some (.boxed .uint64) ∧
    addr.classify = .heap ∧
    ∃ hdr : Header,
      state.readLiveHeader addr = .ok hdr ∧
      hdr.kind = .boxed ∧
      hdr.live = true ∧
      hdr.persistent = false ∧
      hdr.refCount.toNat = n := by
  obtain ⟨cell, found', cellRel⟩ := related.concreteToSemantic loc addr mapped
  rw [found] at found'
  cases Option.some.inj found'
  have liveRel : LiveCellRel state w addr (boxCell v n) := cellRel.live_of_eq_true rfl
  cases liveRel with
  | constructor _ objEq _ _ _ _ _ _ => cases objEq
  | natural _ objEq _ _ _ _ => cases objEq
  | integer _ objEq _ _ _ _ => cases objEq
  | string _ objEq _ _ _ _ => cases objEq
  | array _ objEq _ _ _ _ => cases objEq
  | closure cRel =>
      cases cRel with
      | closure objEq _ _ _ _ _ _ _ _ _ => cases objEq
  | boxed desc objEq objRel rcEq persEq hLive =>
      rename_i bKind bScalar bHdr
      have kindEq : bKind = .uint64 := by
        cases bKind <;> simp [boxCell, semanticBoxCell, BoxedScalarKind.semanticType,
          BoxedScalar.kind, LCNF.ImpureType.uint8, LCNF.ImpureType.uint16,
          LCNF.ImpureType.uint32, LCNF.ImpureType.uint64, LCNF.ImpureType.usize,
          LCNF.ImpureType.float32, LCNF.ImpureType.float] at objEq
        rfl
      subst kindEq
      have facts := MemoryState.PrefixExtension.readLiveHeader_facts state addr bHdr objRel.headerRead
      exact ⟨desc, facts.1, ⟨bHdr, objRel.headerRead, objRel.headerKind, facts.2.2.1, persEq, rcEq⟩⟩

private theorem closureApplication_project_heap0
    {w : RefinementWitness} {application : ClosureApplication}
    {addr cap : Word32} {kinds : Array AbiKind}
    (appRel : ClosureApplicationRel w application addr `project 2 kinds #[.object (.heap 0)])
    (capMapped : w.locations.lookup? 0 = some cap) :
    application.project addr `project 2 1 0 .tobject = .ok (.word32 cap) ∧
    Fir.Wasm.Concrete.ValueRel w .tobject (.word32 cap) (.object (.heap 0)) := by
  have hSize : 0 < kinds.size := by
    rw [appRel.captureKindsSize]
    decide
  obtain ⟨k0, hk0⟩ : ∃ k0, kinds[0]? = some k0 := ⟨kinds[0], Array.getElem?_eq_getElem hSize⟩
  obtain ⟨lane, _, valRel⟩ := appRel.captures 0 k0 (.object (.heap 0)) hk0 rfl
  cases valRel with
  | object hRel =>
      cases hRel with
      | mapped hMap =>
          rw [capMapped] at hMap
          cases Option.some.inj hMap
          obtain ⟨lane', projEq, valRel'⟩ :=
            appRel.project_of_refines 0 .object .tobject (.object (.heap 0)) hk0 rfl rfl
          cases valRel' with
          | object hRel' =>
              cases hRel' with
              | mapped hMap' =>
                  rw [capMapped] at hMap'
                  cases Option.some.inj hMap'
                  exact ⟨projEq, .tobject (.heap (.mapped capMapped))⟩
  | tobject refRel =>
      cases refRel with
      | heap hRel =>
          cases hRel with
          | mapped hMap =>
              rw [capMapped] at hMap
              cases Option.some.inj hMap
              obtain ⟨lane', projEq, valRel'⟩ :=
                appRel.project_of_refines 0 .tobject .tobject (.object (.heap 0)) hk0 rfl rfl
              cases valRel' with
              | tobject refRel' =>
                  cases refRel' with
                  | heap hRel' =>
                      cases hRel' with
                      | mapped hMap' =>
                          rw [capMapped] at hMap'
                          cases Option.some.inj hMap'
                          exact ⟨projEq, .tobject (.heap (.mapped capMapped))⟩

/-- Concrete extension of `SharedBox.applyShared` through capture projection,
live matching before and after take, closure release (`dec c 1`), and
post-release readability of the captured `UInt64` box alongside the dead closure
local `c`. -/
theorem continuation_refines (v : UInt64) :
    ∃ boxed cap allocated addr shared taken application released w,
      allocateBoxedScalar MemoryState.initial (.uint64 v) = .ok (boxed, cap) ∧
      allocateClosure boxed #[`project] #[#[.tobject]] `project 2 #[.tobject] #[.word32 cap] =
        .ok (allocated, addr) ∧
      incrementReference allocated addr 1 true = .ok shared ∧
      w.locations.lookup? 0 = some cap ∧ w.locations.lookup? 1 = some addr ∧
      cap.classify = .heap ∧ cap ≠ Word32.zero ∧
      -- Live matching succeeds before take (`owners = 2`)
      (∀ fn arity fixed,
        closureMatches shared w.closureDispatch w.closureDescriptors addr fn arity fixed =
          .ok (if `project == fn && 2 == arity && 1 == fixed then 1 else 0)) ∧
      -- Shared take transfers ownership and snapshots capture
      Fir.Wasm.Concrete.takeClosureApplication shared #[`project] #[#[.tobject]] addr =
        .ok (taken, application) ∧
      LiveHeapRel taken w (cells v 1 2) ∧
      -- Live matching still succeeds immediately after shared take (`owners = 1`)
      (∀ fn arity fixed,
        closureMatches taken w.closureDispatch w.closureDescriptors addr fn arity fixed =
          .ok (if `project == fn && 2 == arity && 1 == fixed then 1 else 0)) ∧
      -- Proved step beyond take: projecting the captured box yields `cap`
      application.project addr `project 2 1 0 .tobject = .ok (.word32 cap) ∧
      Fir.Wasm.Concrete.ValueRel w .tobject (.word32 cap) (.object (.heap 0)) ∧
      -- Saved-continuation release (`dec c 1`) kills `addr` and drops `cap` rc `2 → 1`
      decrementReference taken addr 1 true w.closureDescriptors = .ok released ∧
      LiveHeapRel released w (releasedCells v) ∧
      released.heapCursor = shared.heapCursor ∧
      -- What remains readable after release: captured box `cap` (loc 0) is live (`rc = 1`) and decodes `v`
      (∃ hdr : Header,
        released.readLiveHeader cap = .ok hdr ∧
        hdr.kind = .boxed ∧ hdr.live = true ∧ hdr.persistent = false ∧ hdr.refCount = 1) ∧
      readBoxedScalar released .uint64 cap = .ok (.uint64 v) ∧
      Fir.Wasm.Concrete.ValueRel w .uint64 (.word64 v) (.scalar (.uint64 v)) ∧
      -- Dead local `c` (`addr`, loc 1) remains mapped & representable yet fails every live check
      DeadCellRel released addr ∧
      released.readLiveHeader addr = .error (.deadObject addr) ∧
      PhysicalValueRel w .object (.i32 (UInt32.ofNat addr.value)) (.object (.heap 1)) ∧
      PhysicalValueRel w .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap 1)) ∧
      (∀ fn arity fixed,
        closureMatches released w.closureDispatch w.closureDescriptors addr fn arity fixed =
          .error (.sourceAddress (.deadObject addr))) ∧
      (∀ (st : Wasm.Store Host) fn arity fixed,
        st.host.runtime.heap = released →
        closureMatchesStep fn arity fixed st [.i32 (UInt32.ofNat addr.value)] =
          trap (clearFailure st) (.runtime (.source (.address (.deadObject addr))))) ∧
      decrementReference released addr 1 true w.closureDescriptors =
        .error (.sourceAddress (.deadObject addr)) ∧
      readBoxedScalar released .uint64 addr =
        .error (.sourceAddress (.deadObject addr)) := by
  obtain ⟨boxed, cap, allocated, addr, shared, taken, application, w,
    hBox, hAlloc, hInc, hCapMap, hAddrMap, hSharedRel, hTake, ⟨kinds, hAppRel⟩,
    hTakenRel, hTakeCursor⟩ := SharedBox.applyShared v
  have hMatchShared : ∀ fn arity fixed,
      closureMatches shared w.closureDispatch w.closureDescriptors addr fn arity fixed =
        .ok (if `project == fn && 2 == arity && 1 == fixed then 1 else 0) :=
    fun fn arity fixed =>
      hSharedRel.closureMatches_refines (cell := parent 2) hAddrMap rfl rfl rfl fn arity fixed
  have hMatchTaken : ∀ fn arity fixed,
      closureMatches taken w.closureDispatch w.closureDescriptors addr fn arity fixed =
        .ok (if `project == fn && 2 == arity && 1 == fixed then 1 else 0) :=
    fun fn arity fixed =>
      hTakenRel.closureMatches_refines (cell := parent 1) hAddrMap rfl rfl rfl fn arity fixed
  obtain ⟨hProj, hCapValRel⟩ := closureApplication_project_heap0 hAppRel hCapMap
  obtain ⟨released, hDec, hReleasedRel, hDecCursor, _⟩ :=
    hTakenRel.decrementReference_refines_with_capacity hAddrMap true (source_release v)
  have hCursor : released.heapCursor = shared.heapCursor :=
    hDecCursor.trans hTakeCursor
  obtain ⟨hCapDesc, hCapClass, hdr, hCapHdr, hCapKind, hCapLive, hCapPers, hCapRcNat⟩ :=
    liveHeapRel_boxed_header hReleasedRel hCapMap rfl
  have hCapNeZero : cap ≠ Word32.zero := by
    intro hZero
    subst hZero
    cases hCapClass
  have hCapRc : hdr.refCount = 1 := by
    apply UInt32.toNat_inj.mp
    simpa using hCapRcNat
  obtain ⟨scalar, hReadBox, hScalarEq, hScalarValRel⟩ :=
    hReleasedRel.readBoxedScalar_heap_refines (kind := .uint64) hCapMap hCapDesc
      (source_unbox_after_release v)
  have hScalarIsV : scalar = .uint64 v := by
    cases scalar with
    | uint64 w64 =>
        simp [BoxedScalar.semanticValue] at hScalarEq
        subst hScalarEq
        rfl
    | uint8 _ | uint16 _ | uint32 _ | usize _ | float32 _ | float _ =>
        simp [BoxedScalar.semanticValue] at hScalarEq
  subst hScalarIsV
  obtain ⟨addr', hAddrMap', hDeadRel, hDeadHdr, hObjRepr, hTobjRepr⟩ :=
    liveHeapRel_dead_heap_still_mapped_and_representable hReleasedRel
      (loc := 1) (cell := deadParent) rfl rfl
  rw [hAddrMap] at hAddrMap'
  cases Option.some.inj hAddrMap'
  obtain ⟨_, _, hAddrHeap, _⟩ := hDeadRel.header
  have hMatchDead : ∀ fn arity fixed,
      closureMatches released w.closureDispatch w.closureDescriptors addr fn arity fixed =
        .error (.sourceAddress (.deadObject addr)) := by
    intro fn arity fixed
    have hClosureHdr :
        readClosureHeader released addr = .error (.sourceAddress (.deadObject addr)) := by
      unfold readClosureHeader
      simp [hAddrHeap, hDeadHdr, liftMemory, ConcreteError.ofMemory, Bind.bind, Except.bind]
    unfold closureMatches readClosureMetadata
    simp [hClosureHdr, Bind.bind, Except.bind]
  have hMatchStepDead : ∀ (st : Wasm.Store Host) fn arity fixed,
      st.host.runtime.heap = released →
      closureMatchesStep fn arity fixed st [.i32 (UInt32.ofNat addr.value)] =
        trap (clearFailure st) (.runtime (.source (.address (.deadObject addr)))) := by
    intro st fn arity fixed hEq
    apply deadHeader_closureMatchesStep_trap hAddrHeap
    simpa [hEq] using hDeadHdr
  have hDecDead :
      decrementReference released addr 1 true w.closureDescriptors =
        .error (.sourceAddress (.deadObject addr)) :=
    (hReleasedRel.decrementReference_deadObject (.mapped hAddrMap) rfl rfl 0 true
      (descriptors := w.closureDescriptors)).1
  have hUnboxDead :
      readBoxedScalar released .uint64 addr =
        .error (.sourceAddress (.deadObject addr)) :=
    (hReleasedRel.readBoxedScalar_deadObject (.mapped hAddrMap) rfl rfl .uint64).1
  exact ⟨boxed, cap, allocated, addr, shared, taken, application, released, w,
    hBox, hAlloc, hInc, hCapMap, hAddrMap, hCapClass, hCapNeZero,
    hMatchShared, hTake, hTakenRel, hMatchTaken, hProj, hCapValRel,
    hDec, hReleasedRel, hCursor,
    ⟨hdr, hCapHdr, hCapKind, hCapLive, hCapPers, hCapRc⟩,
    hReadBox, hScalarValRel,
    hDeadRel, hDeadHdr, hObjRepr, hTobjRepr,
    hMatchDead, hMatchStepDead, hDecDead, hUnboxDead⟩

/-- Explicit boundary contrast combining the erased-field control, the sentinel
ownership no-op, and our saved-continuation dead-local separation:
1. Static core admission does not ensure object-ABI return preservation because
   projecting an `.erased` constructor field yields an unrepresentable `.tobject`
   value (`CoreFragment.Counterexample.refutesPreservation`).
2. An erased capture word (`Word32.zero`) is a sentinel ownership no-op under
   `retainClosureCapture` and checked `decrementReferenceOnceFuel`, unlike the
   real heap box `cap` (`cap.classify = .heap`, `cap ≠ Word32.zero`).
3. Physical representability under `ConcreteRuntimeRel` does not imply cell
   liveness (`concreteRuntimeRel_heap_representable_not_implies_live`): in our
   post-release saved continuation, dead local `c` stays representable while
   only the caller-read box `r` remains live and readable. -/
theorem erased_and_dead_controls (v : UInt64) :
    (∀ w raw, ¬ PhysicalValueRel w .tobject raw .erased) ∧
    (∃ prog entryName, CoreProgram prog entryName ∧ CanonicalCoreProgram prog ∧
      ∀ target hosts, ¬ PreservesCoreExecution prog entryName target hosts) ∧
    (∀ (state : MemoryState) (fuel : Nat) (descs : ClosureDescriptorTable),
      retainClosureCapture state Word32.zero = .ok state ∧
      decrementReferenceOnceFuel fuel state Word32.zero true descs = .ok state) ∧
    (∀ {k : AbiKind}, (k = .object ∨ k = .tobject) →
      ¬ (∀ (concreteRt : ConcreteRuntimeState) (w : RefinementWitness) (rt : RuntimeState)
          (raw : Wasm.Value) (loc : Location),
        ConcreteRuntimeRel concreteRt w rt →
        PhysicalValueRel w k raw (.object (.heap loc)) →
        ∃ cell, findCell? rt.heap loc = some cell ∧ cell.live = true)) ∧
    (∃ released w cap addr,
      LiveHeapRel released w (releasedCells v) ∧
      w.locations.lookup? 0 = some cap ∧
      w.locations.lookup? 1 = some addr ∧
      cap.classify = .heap ∧ cap ≠ Word32.zero ∧
      readBoxedScalar released .uint64 cap = .ok (.uint64 v) ∧
      PhysicalValueRel w .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap 1)) ∧
      released.readLiveHeader addr = .error (.deadObject addr)) := by
  refine ⟨?_, Counterexample.refutesPreservation, ?_,
    fun hk => concreteRuntimeRel_heap_representable_not_implies_live hk, ?_⟩
  · intro w raw hRel
    cases hRel with
    | word32 vr => cases vr
    | word64 vr => cases vr
    | float32Bits vr => cases vr
    | float64Bits vr => cases vr
  · intro state fuel descs
    exact ⟨retainClosureCapture_zero state,
      by simpa using decrementReferenceOnceFuel_sentinel fuel state Word32.zero rfl true descs⟩
  · obtain ⟨_, cap, _, addr, _, _, _, released, w,
      _, _, _, hCapMap, hAddrMap, hCapClass, hCapNeZero,
      _, _, _, _, _, _, _, hRel, _, _, hReadBox, _, _, hDeadHdr, _, hTobjRepr, _, _, _, _⟩ :=
      continuation_refines v
    exact ⟨released, w, cap, addr, hRel, hCapMap, hAddrMap, hCapClass, hCapNeZero,
      hReadBox, hTobjRepr, hDeadHdr⟩

/-- Live-matcher control on the exact `SharedBox` continuation program:
1. Both `program` and `mismatchedProgram` satisfy `supportedProgram` and
   evaluate in source to `.scalar (.uint64 v)` with `releasedCells v`.
2. At the actual fixed capture count `1` and supplied argument kind `.tobject`,
   `projectDecl` compiles a live matcher branch whereas `mismatchedProjectDecl`
   compiles none (`none`), matching `FIR-BUG-wasm-none-live-matcher-requirement`
   without assuming blanket readiness from `supportedProgram`. -/
theorem live_matcher_boundary (externals : ExternalImpl) (v : UInt64) (arg : Value) :
    supportedProgram program = true ∧
    supportedProgram mismatchedProgram = true ∧
    declarationParameterKinds? program projectDecl = some #[.tobject, .tobject] ∧
    declarationParameterKinds? mismatchedProgram mismatchedProjectDecl =
      some #[.tobject, .uint64] ∧
    (compileClosureCandidateAt r c .tobject [.localGet p] #[.tobject] projectDecl
      #[.tobject, .tobject] 1).isSome = true ∧
    compileClosureCandidateAt r c .tobject [.localGet p] #[.tobject] mismatchedProjectDecl
      #[.tobject, .uint64] 1 = none ∧
    ExecEvaluates externals (startWith u64Type v arg)
      (ReturnedObservation (releasedCells v) (.scalar (.uint64 v))) := by
  refine ⟨by cbv, by cbv, by cbv, by cbv,
    by decide +kernel, by decide +kernel, (source_steps_with u64Type externals v arg).2.2⟩

end FirBlueprint.Targets.SharedBox.Continuation
