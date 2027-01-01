module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedResetReuse
public import FirTalos.HostedCaseDefault
public import FirTalos.HostedReadControl
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all FirTalos.HostedConstants
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedAllocation
import all FirTalos.HostedConstructors
import all FirTalos.HostedReadResolver
import all FirTalos.HostedDecrement
import all FirTalos.HostedUpdateSteps
import all FirTalos.HostedBalancedRC
import Fir.LeanIR.CoreBodies

/-!
# Hosted Reset/Reuse Execution & Simulation

Executes any `ResetReuseBody` (including constructor updates
`oset`/`uset`/`sset`/`setTag`, shallow `del`, checked/unchecked `inc`/`dec`,
heap/enum `ctor`, projections, scalar literals, multi-arm `cases` on both
`UInt8` scalars and tagged/heap constructors, and arbitrary-arity nested
`jp`/`jmp`) on the concrete structured hosted Wasm machine, establishing:
- `ResetReuseBody.run_or_exhaust`: either exact matched termination at `.ret`
  with extended `AddrMap`, preserved `HeapRel`, preserved persistent cells, and
  matching return value, OR a genuine heap-exhaustion `ValidCut` at a reference
  constructor allocation.
- `ResetReuseBody.source_terminates`: under `NoLocalFault`, every
  `ResetReuseBody` terminates in the source machine at `.ret`.
- `smallRun_transport_resetReuse`: `SmallRun` transports across external
  oracles because `ResetReuseBody` makes no declaration or external calls.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation
open private Elided.lower from FirTalos.HostedContinuation
open private return_adapted return_source from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private Push scalar_shape from FirTalos.HostedConstants
open private literal_compiled from Fir.Compiler.HeapLiterals
open private alloc_return from FirTalos.HostedAllocation
open private load_constructor from FirTalos.HostedConstructors
open private validator_bind_ok from FirTalos.HostedReadResolver
open Fir.LeanIR.Spec.RC (bindList bind_eq)
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private ctor_write_sizes exec_binary_void_call
  source_oset_step source_uset_step source_sset_step source_setTag_step source_del_step
  heapObj_word32_of_modifyCtor from FirTalos.HostedUpdateSteps
open private persistentPreserved_refl persistentPreserved_trans persistentPreserved_alloc
  persistentPreserved_retains persistentPreserved_release
  persistentPreserved_setIfInBounds_of_nonPersistent genuineCaches_of_persistentPreserved NoFail
  noFail_pure noFail_bind noFail_need noFail_ensure noFail_live noFail_ctorAt noFail_checkedValue
  noFail_continueLet noFail_scopeArg noFail_arrayMapM noFail_tag noFail_scalarRead noFail_unbox
  noFail_releaseAt progress_of_runCode_noFail refCtor_progress inc_progress dec_progress
  return_progress literal_progress_rt enum_source_rt read_progress_rt skip_progress_rt
  step_oracle_indep_code spec_stopped step_ret_nil_stops step_return_next evalLet_step_of_rhs
  from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)

/-! ## Section 1: Persistent preservation and `NoFail` progress for updates, branches, and joins -/

theorem persistentPreserved_modifyCtor
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    (ok : Spec.modifyCtor h v f = .ok h') :
    PersistentPreserved h h' := by
  obtain ⟨l, c, k, k', _, atCell, _, excl, _, _, rfl⟩ := spec_modifyCtor_decompose ok
  have nonPers : c.persistent = false := by
    unfold Spec.HeapCell.exclusive at excl
    cases hP : c.persistent <;> simp_all
  exact persistentPreserved_setIfInBounds_of_nonPersistent atCell nonPers

theorem persistentPreserved_del
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (ok : specDel h v = .ok h') :
    PersistentPreserved h h' := by
  cases v with
  | erased =>
      simp [specDel, pure, Except.pure] at ok
      subst h'; exact persistentPreserved_refl h
  | scalar _ => simp [specDel, Spec.need, Spec.Value.loc?, bind, Except.bind] at ok
  | object ref =>
      cases ref with
      | tagged _ _ => simp [specDel, Spec.need, Spec.Value.loc?, bind, Except.bind] at ok
      | heap l =>
          unfold specDel Spec.need Spec.ensure at ok
          simp only [Spec.Value.loc?, bind, Except.bind] at ok
          cases hLive : Spec.live h l with
          | error _ => simp [hLive] at ok
          | ok c =>
              obtain ⟨atCell, _⟩ := spec_live_iff.mp hLive
              simp only [hLive] at ok
              cases hObj : c.object with
              | ctor k =>
                  simp only [hObj] at ok
                  cases hExcl : c.exclusive with
                  | false => simp [hExcl] at ok
                  | true =>
                      simp only [hExcl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
                      subst h'
                      have nonPers : c.persistent = false := by
                        unfold Spec.HeapCell.exclusive at hExcl
                        cases hP : c.persistent <;> simp_all
                      exact persistentPreserved_setIfInBounds_of_nonPersistent atCell nonPers
              | _ => simp [hObj] at ok

private theorem noFail_modifyCtor {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    (hf : ∀ c, NoFail (f c)) : NoFail (Spec.modifyCtor h v f) := by
  unfold Spec.modifyCtor
  refine noFail_bind (noFail_need _) fun l => noFail_bind (noFail_live h l) fun c =>
    noFail_bind (noFail_ensure _ _) fun _ => ?_
  cases c.object with
  | ctor k => exact noFail_bind (hf k) fun _ => noFail_pure _
  | _ => intro _ hEq; cases hEq

private theorem fvar_eq_of_beq {a b : FVarId} (h : (a == b) = true) : a = b := by
  exact Fir.LeanIR.CoreBodies.fvarId_lawfulBEq.eq_of_beq h

private theorem fvar_beq_self (a : FVarId) : (a == a) = true := by
  exact Fir.LeanIR.CoreBodies.fvarId_lawfulBEq.rfl

private theorem scalarType_eq_of_impure_beq {a b : ScalarType}
    (h : (ImpureType.scalar a == ImpureType.scalar b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem mem_of_lookup_fvar_eq_some {α : Type} {xs : List (FVarId × α)}
    {x : FVarId} {v : α} (h : xs.lookup x = some v) : (x, v) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons p xs ih =>
      simp only [List.lookup] at h
      cases hEq : (x == p.1) with
      | true =>
          simp only [hEq, Option.some.injEq] at h
          have hP : x = p.1 := fvar_eq_of_beq hEq
          cases p; dsimp only at hP h; subst hP; subst h
          exact List.mem_cons_self ..
      | false =>
          simp only [hEq] at h
          exact List.mem_cons_of_mem _ (ih h)

private theorem list_zip_reverse {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (xs.zip ys).reverse = xs.reverse.zip ys.reverse
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.reverse_cons]
      rw [list_zip_reverse h]
      have hLen : xs.reverse.length = ys.reverse.length := by simp [h]
      have hApp : ∀ {l1 : List α} {l2 : List β} (a : α) (b : β),
          l1.length = l2.length → (l1 ++ [a]).zip (l2 ++ [b]) = l1.zip l2 ++ [(a, b)] := by
        intro l1
        induction l1 with
        | nil => intro l2 a b hl; cases l2 with | nil => rfl | cons _ _ => simp at hl
        | cons u us ih =>
            intro l2 a b hl
            cases l2 with
            | nil => simp at hl
            | cons v vs =>
                simp only [List.cons_append, List.zip_cons_cons]
                congr 1; exact ih a b (by simpa using hl)
      rw [hApp x y hLen]

private theorem noFail_ctorWrite {c : Spec.Constructor .bits32} {i off : Nat}
    {sv : Spec.ScalarValue .bits32} : NoFail (c.write i off sv) := by
  unfold Spec.Constructor.write Spec.Constructor.width
  refine noFail_bind (noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _) fun n => ?_
  dsimp only
  refine noFail_bind ?_ fun _ => noFail_pure _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' [:n].start [:n].size [:n].step = xs
  have hLoop : ∀ (l : List Nat) (arr : Array (Option UInt8)),
      NoFail (forIn l arr (fun k bytes =>
        (pure (ForInStep.yield
          (bytes.setIfInBounds (off + k) (some (sv.bits / 256 ^ k).toUInt8))) :
          Spec.Exec (ForInStep (Array (Option UInt8)))))) := by
    intro l
    induction l with
    | nil => intro _; exact noFail_pure _
    | cons x xs ih =>
        intro arr
        simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]
        exact ih _
  exact hLoop xs c.scalarBytes

private theorem noFail_bindParams {base : Spec.Env .bits32}
    {ps : Array (LCNF.Param .impure)} {vs : Array (Spec.Value .bits32)} :
    NoFail (Spec.bindParams base ps vs) := by
  by_cases hSz : ps.size = vs.size
  · rw [bind_eq base hSz]
    have go : ∀ (pl : List (LCNF.Param .impure)) (vl : List (Spec.Value .bits32))
        (env : Spec.Env .bits32), NoFail (bindList env pl vl) := by
      intro pl
      induction pl with
      | nil => intro _ _; exact noFail_pure _
      | cons p ps' ih =>
          intro vl env
          cases vl with
          | nil => intro _ h; cases h
          | cons v vs' =>
              simp only [bindList]
              exact noFail_bind (noFail_need _) fun t =>
                noFail_bind (noFail_checkedValue v t) fun w => ih vs' _
    exact go ps.toList vs.toList base
  · intro why hErr
    simp [Spec.bindParams, Spec.ensure, hSz, bind, Except.bind] at hErr

private theorem oset_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {i : Nat} {arg : Spec.Arg} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input) (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.oset x i arg tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.oset x i arg tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCode
  dsimp only [Spec.runCode]
  refine noFail_bind (noFail_scopeArg sc arg) fun v => ?_
  cases v with
  | scalar _ => intro _ h; cases h
  | _ =>
      exact noFail_bind (noFail_need _) fun objVal =>
        noFail_bind (noFail_modifyCtor fun c =>
          noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _) fun _ => noFail_pure _

private theorem uset_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {i : Nat} {y : FVarId} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input) (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.uset x i y tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.uset x i y tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCode
  dsimp only [Spec.runCode]
  refine noFail_bind (noFail_need _) fun yv => ?_
  cases yv with
  | scalar s =>
      cases s with
      | usize _ =>
          exact noFail_bind (noFail_need _) fun objVal =>
            noFail_bind (noFail_modifyCtor fun c =>
              noFail_bind (noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _) fun _ =>
                noFail_pure _) fun _ => noFail_pure _
      | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem sset_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {i off : Nat} {y : FVarId} {ty : Expr} {tail : Spec.Code}
    {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input) (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.sset x i off y ty tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.sset x i off y ty tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCode
  dsimp only [Spec.runCode]
  refine noFail_bind (noFail_need _) fun yv => ?_
  cases yv with
  | scalar sv =>
      exact noFail_bind (noFail_ensure _ _) fun _ =>
        noFail_bind (noFail_need _) fun objVal =>
          noFail_bind (noFail_modifyCtor fun _ => noFail_ctorWrite) fun _ => noFail_pure _
  | _ => intro _ h; cases h

private theorem setTag_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {tag : Nat} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input) (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.setTag x tag tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.setTag x tag tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCode
  dsimp only [Spec.runCode]
  exact noFail_bind (noFail_ensure _ _) fun _ =>
    noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_modifyCtor fun _ => noFail_pure _) fun _ => noFail_pure _

private theorem del_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input) (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.del x tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.del x tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCode
  dsimp only [Spec.runCode]
  refine noFail_bind (noFail_need _) fun v => ?_
  cases v with
  | erased => exact noFail_pure _
  | _ =>
      refine noFail_bind (noFail_need _) fun l =>
        noFail_bind (noFail_live _ l) fun c => ?_
      cases c.object with
      | ctor _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
      | _ => intro _ h; cases h

private theorem cases_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {cs : LCNF.Cases .impure} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input) (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.cases cs), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.cases cs), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCode
  dsimp only [Spec.runCode]
  refine noFail_bind (noFail_need _) fun discr =>
    noFail_bind ?_ fun tag => noFail_bind (noFail_need _) fun alt => ?_
  · cases discr with
    | object ref =>
        cases ref with
        | tagged _ _ => exact noFail_pure _
        | heap _ => exact noFail_bind (noFail_ctorAt _ _) fun _ => noFail_pure _
    | scalar s =>
        cases s with
        | uint8 _ | uint16 _ | uint32 _ => exact noFail_pure _
        | _ => intro _ h; cases h
    | erased => intro _ h; cases h
  · cases alt with
    | ctorAlt info _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
    | default _ => exact noFail_pure _
    | alt _ _ _ h => nomatch h

private theorem jmp_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {j : FVarId} {args : Array Spec.Arg} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input) (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.jmp j args), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.jmp j args), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCode
  dsimp only [Spec.runCode]
  exact noFail_bind (noFail_need _) fun jc =>
    noFail_bind (noFail_arrayMapM (fun a => noFail_scopeArg sc a) args) fun vals =>
      noFail_bind noFail_bindParams fun _ => noFail_pure _

/-! ## Section 2: Structured Wasm execution primitives on arbitrary label frames -/

/-- Every frame on the stack is an empty-stack zero-result structured `.label`
frame (created by `.block 0 0` or `.iff 0 0`). -/
def LabelsOnly (frames : List StructuredWasmFrame) : Prop :=
  ∀ f ∈ frames, ∃ rest, f = .label 0 [] rest

theorem atTime_add_of_returnMachine {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial mid finish : StructuredWasmState Host} {time k : Nat}
    (pre : atTime (returnMachine cache trap wm env) initial time = .inr mid)
    (suffix : atTime (returnMachine cache trap wm env) mid k = .inr finish) :
    atTime (returnMachine cache trap wm env) initial (time + k) = .inr finish := by
  induction k generalizing finish with
  | zero => cases suffix; exact pre
  | succ k ih =>
      rw [atTime_succ] at suffix
      cases hM : atTime (returnMachine cache trap wm env) mid k with
      | inl _ => rw [hM] at suffix; cases suffix
      | inr st =>
          rw [hM] at suffix
          rw [Nat.add_succ, atTime_succ, ih hM]
          exact success_at_time suffix (time + k)

/-- Returning a local value unwinds arbitrarily many zero-arity `.label` frames
and terminates with the matching concrete value. -/
theorem execute_return_frames {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {idx time : Nat} {c : ConcreteValue}
    {outer : Wasm.Program} {frames : List StructuredWasmFrame}
    (targetAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls ([.localGet idx, .ret] ++ outer), frames⟩)
    (read : ls.get idx = some (physicalOfLane c.toLaneValue))
    (empty : ls.values = [])
    (onlyLabels : LabelsOnly frames) :
    atTime (returnMachine cache trap wm env) initial (time + frames.length + 4) =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
  let val := physicalOfLane c.toLaneValue
  have step1 : atTime (returnMachine cache trap wm env) initial (time + 1) =
      .inr ⟨store, .running { ls with values := [val] } (.ret :: outer), frames⟩ := by
    rw [atTime_succ, targetAt]
    simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal,
      hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def, read, empty, val]
  have step2 : atTime (returnMachine cache trap wm env) initial (time + 2) =
      .inr ⟨store, .returning [val], frames⟩ := by
    rw [show time + 2 = (time + 1) + 1 by omega, atTime_succ, step1]
    rfl
  have unwind : ∀ (fs : List StructuredWasmFrame) (t : Nat),
      LabelsOnly fs →
      atTime (returnMachine cache trap wm env) initial t =
        .inr ⟨store, .returning [val], fs⟩ →
      atTime (returnMachine cache trap wm env) initial (t + fs.length) =
        .inr ⟨store, .returning [val], []⟩ := by
    intro fs
    induction fs with
    | nil => intro t _ h; simpa using h
    | cons f fs ih =>
        intro t hLbl hAt
        obtain ⟨rest, rfl⟩ := hLbl f (List.mem_cons_self ..)
        have hNext : atTime (returnMachine cache trap wm env) initial (t + 1) =
            .inr ⟨store, .returning [val], fs⟩ := by
          rw [atTime_succ, hAt]; rfl
        have hDone := ih (t + 1) (fun g hg => hLbl g (List.mem_cons_of_mem _ hg)) hNext
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDone
  have unwound := unwind frames (time + 2) onlyLabels step2
  have halted : atTime (returnMachine cache trap wm env) initial (time + frames.length + 3) =
      .inr ⟨store, .halted [val], []⟩ := by
    rw [show time + frames.length + 3 = (time + 2 + frames.length) + 1 by omega,
      atTime_succ, unwound]
    rfl
  rw [show time + frames.length + 4 = (time + frames.length + 3) + 1 by omega,
    atTime_succ, halted]
  simp only [returnMachine, targetStepWithTerminal, readReturn, val, returnedLane_physical]

/-- Executing `.br depth` unwinds `depth` enclosing `.label` frames and resumes
execution at the target `.label 0 [] targetRest` continuation. -/
theorem exec_br_frames {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {time : Nat} {anyRest targetRest : Wasm.Program}
    {prefixFrames outerFrames : List StructuredWasmFrame}
    (onlyPrefix : LabelsOnly prefixFrames)
    (empty : ls.values = [])
    (targetAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (.br prefixFrames.length :: anyRest),
        prefixFrames ++ .label 0 [] targetRest :: outerFrames⟩) :
    atTime (returnMachine cache trap wm env) initial (time + prefixFrames.length + 2) =
      .inr ⟨store, .running ls targetRest, outerFrames⟩ := by
  have stepBr : atTime (returnMachine cache trap wm env) initial (time + 1) =
      .inr ⟨store, .breaking prefixFrames.length ls,
        prefixFrames ++ .label 0 [] targetRest :: outerFrames⟩ := by
    rw [atTime_succ, targetAt]; rfl
  have unwind : ∀ (fs : List StructuredWasmFrame) (t : Nat),
      LabelsOnly fs →
      atTime (returnMachine cache trap wm env) initial t =
        .inr ⟨store, .breaking fs.length ls, fs ++ .label 0 [] targetRest :: outerFrames⟩ →
      atTime (returnMachine cache trap wm env) initial (t + fs.length) =
        .inr ⟨store, .breaking 0 ls, .label 0 [] targetRest :: outerFrames⟩ := by
    intro fs
    induction fs with
    | nil => intro t _ h; simpa using h
    | cons f fs ih =>
        intro t hLbl hAt
        obtain ⟨r, rfl⟩ := hLbl f (List.mem_cons_self ..)
        have hNext : atTime (returnMachine cache trap wm env) initial (t + 1) =
            .inr ⟨store, .breaking fs.length ls, fs ++ .label 0 [] targetRest :: outerFrames⟩ := by
          rw [atTime_succ, hAt]; rfl
        have hDone := ih (t + 1) (fun g hg => hLbl g (List.mem_cons_of_mem _ hg)) hNext
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDone
  have unwound := unwind prefixFrames (time + 1) onlyPrefix stepBr
  rw [show time + prefixFrames.length + 2 = (time + 1 + prefixFrames.length) + 1 by omega,
    atTime_succ, unwound]
  simp only [returnMachine, targetStepWithTerminal, List.take_zero, List.nil_append]
  have hLsEq : ({ ls with values := [] } : Wasm.Locals) = ls := by
    cases ls; simp_all
  rw [hLsEq]

/-! ### `getTag` refinement on mixed heaps and `.objectTag` case execution -/

theorem getTagStep_of_heapRel
    {tables : ClosureTables} {h : Spec.Heap .bits32} {m : AddrMap}
    {store : Wasm.Store Host} {discr : Spec.Value .bits32} {a : Word32} {tag : Nat}
    (heap : HeapRel tables h store.host.runtime.heap m)
    (val : SpecValueRel m (.word32 a) discr)
    (isObj : ∃ ref, discr = .object ref)
    (hDiscr : Spec.discriminator h discr = .ok tag) :
    getTagFn.invoke store [.i32 (UInt32.ofNat a.value)] =
      .Return [.i64 (UInt64.ofNat tag)] (clearFailure store) := by
  obtain ⟨ref, rfl⟩ := isObj
  have hWordEq : ∀ w : Word32, Word32.ofUInt32 (UInt32.ofNat w.value) = w := by
    intro w; cases w with
    | mk v hv =>
        have hv2 : v < 4294967296 := hv
        simp [Word32.ofUInt32, Nat.mod_eq_of_lt hv2]
  cases val with
  | tagged n bound =>
      simp only [Spec.discriminator, Except.ok.injEq] at hDiscr
      subst tag
      have hRead : readTag store.host.runtime.heap (Word32.encodeImmediate n bound) =
          .ok (UInt64.ofNat n) := by
        unfold readTag
        rw [classify_encodeImmediate_bits32, decode_encodeImmediate_bits32]
        rfl
      simp [getTagFn, getTagStep, hWordEq, clearFailure, hRead]
  | heap l _ map isHeap =>
      simp only [Spec.discriminator] at hDiscr
      obtain ⟨c, hCtor, hEq⟩ := Spec.bind_ok hDiscr
      cases hEq
      unfold Spec.ctorAt at hCtor
      obtain ⟨l', hLoc, hCtor⟩ := Spec.bind_ok hCtor
      simp only [Spec.need, Spec.Value.loc?, Except.ok.injEq] at hLoc
      subst l'
      obtain ⟨cell, hLive, hCtor⟩ := Spec.bind_ok hCtor
      obtain ⟨atCell, alive⟩ := spec_live_iff.mp hLive
      cases hObj : cell.object with
      | ctor k =>
          rw [hObj] at hCtor; cases hCtor
          obtain ⟨hdr, hReadHdr, _, _, hBody⟩ := heap.at_live atCell alive map
          simp only [ObjectRel, hObj] at hBody
          obtain ⟨hdr2, hReadHdr2, hKind, _, _, hAux0, _, _, _, _⟩ := hBody.header
          have hRead : readTag store.host.runtime.heap a = .ok (UInt64.ofNat c.tag) := by
            unfold readTag
            rw [isHeap]
            simp only [liftMemory, hReadHdr2, hKind, bind, Except.bind]
            have hEqKind : (ObjectKind.constructor == ObjectKind.constructor) = true := by decide
            simp [hEqKind, hAux0, pure, Except.pure]
          simp [getTagFn, getTagStep, hWordEq, clearFailure, hRead]
      | _ => rw [hObj] at hCtor; simp [throw, throwThe, MonadExceptOf.throw] at hCtor

theorem objectTag_test_exec_frames
    {spell : Name → String} {src : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {store : Wasm.Store Host} {locals : Wasm.Locals}
    {discrIndex getTagIndex : Nat} {a : Word32} {actualTag expectedTag : UInt64}
    {thenBody elseBody rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (called : callIndex? src (.runtime .getTag) = some getTagIndex)
    (found : locals.get discrIndex = some (.i32 (UInt32.ofNat a.value)))
    (ready : clearFailure store = store)
    (invoke : getTagFn.invoke store [.i32 (UInt32.ofNat a.value)] =
      .Return [.i64 actualTag] (clearFailure store)) :
    atTime (returnMachine cache trap target.wasmModule hosts.env)
      ⟨store, .running locals
        ([.localGet discrIndex, .call getTagIndex, .constI64 expectedTag, .eqI64,
          .iff 0 0 thenBody elseBody] ++ rest), frames⟩ 5 =
    .inr ⟨store, .running locals
      (if actualTag = expectedTag then thenBody else elseBody),
      .label 0 locals.values rest :: frames⟩ := by
  rw [ready] at invoke
  let machine := returnMachine cache trap target.wasmModule hosts.env
  have s0 : machine 0
      ⟨store, .running locals
        ([.localGet discrIndex, .call getTagIndex, .constI64 expectedTag, .eqI64,
          .iff 0 0 thenBody elseBody] ++ rest), frames⟩ =
      .inr ⟨store, .running { locals with values := .i32 (UInt32.ofNat a.value) :: locals.values }
        (.call getTagIndex :: .constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest),
        frames⟩ := by
    simp only [machine, returnMachine, List.cons_append, List.nil_append, targetStepWithTerminal,
      hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def, found]
  obtain ⟨_, callStep⟩ := return_step (args := [.i32 (UInt32.ofNat a.value)])
    (results := [.i64 actualTag]) hostedAtomic (fun s => s.host.runtime.trace)
    (readReturn cache) (classifyHeapTrap (viewEvents id) trap) adapted resolved called
    (hf := getTagFn) rfl rfl rfl invoke locals locals.values
    (.constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest) frames
  have s1 : machine 1
      ⟨store, .running { locals with values := .i32 (UInt32.ofNat a.value) :: locals.values }
        (.call getTagIndex :: .constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest),
        frames⟩ =
      .inr ⟨store, .running { locals with values := .i64 actualTag :: locals.values }
        (.constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest), frames⟩ :=
    callStep 1
  have s2 : machine 2
      ⟨store, .running { locals with values := .i64 actualTag :: locals.values }
        (.constI64 expectedTag :: .eqI64 :: .iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running { locals with values := .i64 expectedTag :: .i64 actualTag :: locals.values }
        (.eqI64 :: .iff 0 0 thenBody elseBody :: rest), frames⟩ := by
    simp [machine, returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def]
  have s3 : machine 3
      ⟨store, .running { locals with values := .i64 expectedTag :: .i64 actualTag :: locals.values }
        (.eqI64 :: .iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running { locals with values := .i32 (if actualTag = expectedTag then 1 else 0) :: locals.values }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩ := by
    simp [machine, returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def]
  have s4 : machine 4
      ⟨store, .running { locals with values := .i32 (if actualTag = expectedTag then 1 else 0) :: locals.values }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running locals
        (if actualTag = expectedTag then thenBody else elseBody),
        .label 0 locals.values rest :: frames⟩ := by
    by_cases hEq : actualTag = expectedTag <;>
      simp [machine, returnMachine, targetStepWithTerminal, hEq]
  change atTime machine _ 5 = _
  rw [atTime_succ, atTime_succ, atTime_succ, atTime_succ, atTime_succ, atTime_zero]
  simp only [s0, s1, s2, s3, s4]

/-! ### Validation flow invariant (ruling out unsupported `UInt16`/`UInt32` `.getTag`) -/

private theorem checkInstructions_append_ok {vctx : Fir.Wasm.CheckContext}
    {s? : Option Fir.Wasm.OperandStack} {xs ys : List Fir.Wasm.Instruction}
    {flow : Fir.Wasm.Flow}
    (ok : Fir.Wasm.checkInstructions vctx s? (xs ++ ys) = .ok flow) :
    ∃ f1 f2, Fir.Wasm.checkInstructions vctx s? xs = .ok f1 ∧
      Fir.Wasm.checkInstructions vctx f1.fallthrough ys = .ok f2 ∧
      flow.fallthrough = f2.fallthrough ∧
      flow.branches = f1.branches ++ f2.branches := by
  induction xs generalizing s? flow with
  | nil =>
      refine ⟨{ fallthrough := s?, branches := [] }, flow, rfl, ok, rfl, rfl⟩
  | cons x xs ih =>
      rw [List.cons_append, Fir.Wasm.checkInstructions_cons] at ok
      cases h1 : Fir.Wasm.checkInstruction vctx s? x with
      | error e => simp [h1, bind, Except.bind] at ok
      | ok fx =>
          simp only [h1, bind, Except.bind] at ok
          cases h2 : Fir.Wasm.checkInstructions vctx fx.fallthrough (xs ++ ys) with
          | error e => simp [h2] at ok
          | ok fRest =>
              simp only [h2, pure, Except.pure, Except.ok.injEq] at ok
              subst flow
              obtain ⟨fxs, fys, hXs, hYs, hFt, hBr⟩ := ih h2
              refine ⟨{ fallthrough := fxs.fallthrough, branches := fx.branches ++ fxs.branches },
                fys, ?_, hYs, hFt, by simp [hBr, List.append_assoc]⟩
              rw [Fir.Wasm.checkInstructions_cons, h1]
              simp [hXs, bind, Except.bind, pure, Except.pure]

private theorem checkInstructions_fallthrough_some_of_all_simple
    {vctx : Fir.Wasm.CheckContext} {s : Fir.Wasm.OperandStack}
    {xs : List Fir.Wasm.Instruction} {flow : Fir.Wasm.Flow}
    (allSimple : ∀ i ∈ xs, i.hasSimpleFallthrough)
    (ok : Fir.Wasm.checkInstructions vctx (some s) xs = .ok flow) :
    flow.fallthrough.isSome = true ∧ flow.branches = [] := by
  induction xs generalizing s flow with
  | nil => cases ok; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
      rw [Fir.Wasm.checkInstructions_cons] at ok
      cases h1 : Fir.Wasm.checkInstruction vctx (some s) x with
      | error e => simp [h1, bind, Except.bind] at ok
      | ok fx =>
          simp only [h1, bind, Except.bind] at ok
          cases h2 : Fir.Wasm.checkInstructions vctx fx.fallthrough xs with
          | error e => simp [h2] at ok
          | ok fRest =>
              simp only [h2, pure, Except.pure, Except.ok.injEq] at ok
              subst flow
              have hxSimple := allSimple x (List.mem_cons_self ..)
              have hSome := Fir.Wasm.checkInstruction_fallthrough_some_of_simple
                vctx s x hxSimple fx h1
              have hNoBr := Fir.Wasm.checkInstruction_branches_nil_of_simple
                vctx (some s) x hxSimple fx h1
              cases hFt : fx.fallthrough with
              | none => simp [hFt] at hSome
              | some s' =>
                  rw [hFt] at h2
                  obtain ⟨hRSome, hRBr⟩ := ih (fun i hi => allSimple i (List.mem_cons_of_mem _ hi)) h2
                  exact ⟨hRSome, by simp [hNoBr, hRBr]⟩

private theorem checkInstructions_getTag_not_wide_scalar
    {vctx : Fir.Wasm.CheckContext} {s : Fir.Wasm.OperandStack}
    {x : FVarId} {rest : List Fir.Wasm.Instruction} {flow : Fir.Wasm.Flow}
    (ok : Fir.Wasm.checkInstructions vctx (some s) (.localGet x :: .call (.runtime .getTag) :: rest) = .ok flow) :
    vctx.localKind? x ≠ some .uint16 ∧ vctx.localKind? x ≠ some .uint32 := by
  rw [Fir.Wasm.checkInstructions_cons] at ok
  cases h1 : Fir.Wasm.checkInstruction vctx (some s) (.localGet x) with
  | error e => simp [h1, bind, Except.bind] at ok
  | ok f1 =>
      simp only [h1, bind, Except.bind] at ok
      cases h2 : Fir.Wasm.checkInstructions vctx f1.fallthrough (.call (.runtime .getTag) :: rest) with
      | error e => simp [h2] at ok
      | ok f2 =>
          unfold Fir.Wasm.checkInstruction at h1
          cases hLk : vctx.localKind? x with
          | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at h1
          | some k =>
              simp only [hLk, pure, Except.pure, Except.ok.injEq] at h1
              subst f1
              rw [Fir.Wasm.checkInstructions_cons] at h2
              cases hCall : Fir.Wasm.checkInstruction vctx (some (s ++ [k])) (.call (.runtime .getTag)) with
              | error e => simp [hCall, bind, Except.bind] at h2
              | ok fCall =>
                  unfold Fir.Wasm.checkInstruction at hCall
                  cases hSig : vctx.callSignature? (.runtime .getTag) with
                  | none => simp [hSig, throw, throwThe, MonadExceptOf.throw] at hCall
                  | some sig =>
                      have hSigEq : sig = RuntimeOp.getTag.signature := by
                        unfold Fir.Wasm.CheckContext.callSignature? at hSig
                        cases hIdx : vctx.index? with
                        | some idx =>
                            rw [hIdx] at hSig
                            simp only [Fir.Wasm.CheckIndex.callSignature?] at hSig
                            split at hSig <;> cases hSig; rfl
                        | none =>
                            rw [hIdx] at hSig
                            simp only [Fir.Wasm.Module.callSignature?] at hSig
                            split at hSig <;> cases hSig; rfl
                      subst sig
                      have hPopOk : ∃ stk, Fir.Wasm.popKinds vctx.function.name (s ++ [k]) [.tobject] = .ok stk := by
                        simp only [hSig, RuntimeOp.signature] at hCall
                        obtain ⟨st?, hMap, _⟩ := Concrete.validator_bind_ok hCall
                        simp only [Option.mapM, Functor.map, Except.map] at hMap
                        cases hP : Fir.Wasm.popKinds vctx.function.name (s ++ [k]) [.tobject] with
                        | error _ => simp [hP, Bind.bind, Except.bind] at hMap
                        | ok stk => exact ⟨stk, rfl⟩
                      obtain ⟨stk, hPop⟩ := hPopOk
                      unfold Fir.Wasm.popKinds at hPop
                      have hDrop : (s ++ [k]).drop (s.length + 1 - 1) = [k] := by simp
                      have hNotLt : ¬ (s.length + 1 < 1) := by omega
                      simp only [List.length_append, List.length_singleton, hNotLt, ↓reduceIte,
                        hDrop, Fir.Wasm.stackMatches, beq_self_eq_true, Bool.true_and,
                        List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
                        Bool.and_true] at hPop
                      have hCompat : k.leanCompatible .tobject = true := by
                        cases hC : k.leanCompatible .tobject with
                        | true => rfl
                        | false => simp [hC, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hPop
                      constructor <;> (intro hEq; cases hEq; exact absurd hCompat (by decide))

/-! ### Local environment preservation across `LocalUpdate` and `compileJump` -/

theorem findFVar?_inj_name {xs : LocalKinds} {x y : FVarId} {i : Nat}
    (hx : findFVar? xs x = some i) (hy : findFVar? xs y = some i) :
    x.name = y.name := by
  induction xs generalizing i with
  | nil => simp [findFVar?] at hx
  | cons p xs ih =>
      simp only [findFVar?] at hx hy
      by_cases hX : (p.fst.name == x.name) = true
      · simp only [hX, ↓reduceIte, Option.some.injEq] at hx
        subst i
        by_cases hY : (p.fst.name == y.name) = true
        · exact (beq_iff_eq.mp hX).symm.trans (beq_iff_eq.mp hY)
        · simp only [hY, Bool.false_eq_true, ↓reduceIte] at hy
          cases hRec : findFVar? xs y <;> simp [hRec] at hy
      · simp only [hX, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases hY : (p.fst.name == y.name) = true
        · simp only [hY, ↓reduceIte, Option.some.injEq] at hy
          subst i
          cases hRec : findFVar? xs x <;> simp [hRec] at hx
        · simp only [hY, Bool.false_eq_true, ↓reduceIte] at hy
          cases hRx : findFVar? xs x with
          | none => simp [hRx] at hx
          | some ix =>
              cases hRy : findFVar? xs y with
              | none => simp [hRy] at hy
              | some iy =>
                  simp only [hRx, Option.map_some, Option.some.injEq] at hx
                  simp only [hRy, Option.map_some, Option.some.injEq] at hy
                  have hIxIy : ix = iy := by omega
                  subst hIxIy
                  exact ih hRx hRy

/-- Updating a single local slot `x` preserves `LocalImage` for any scope whose
bound variables are name-disjoint from `x`. -/
def LocalImage.preserve_of_update {m m' : AddrMap} {sc : Spec.Scope .bits32}
    {fn : Fir.Wasm.Function} {ls out : Wasm.Locals} {x : FVarId} {idx : Nat}
    {val : Wasm.Value}
    (image : LocalImage m sc (fun _ => True) fn ls)
    (ext : m.Extends m')
    (found : findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx)
    (disjoint : ∀ y, (sc.env.lookup y).isSome → y.name ≠ x.name)
    (write : LocalUpdate ls out idx val)
    (pars : out.params.length = ls.params.length)
    (locals : out.locals.length = ls.locals.length) :
    LocalImage m' sc (fun _ => True) fn out where
  locals := fun y => if (sc.env.lookup y).isSome then image.locals y else none
  shape := by rw [pars, locals]; exact image.shape
  reads := by
    intro y v _ hGet
    have hSome : (sc.env.lookup y).isSome = true := by
      unfold Spec.Scope.get Spec.need at hGet
      cases hL : sc.env.lookup y <;> simp [hL] at hGet ⊢
    obtain ⟨c, hLoc, hRel⟩ := image.reads trivial hGet
    exact ⟨c, by simp [hSome, hLoc], hRel.mono ext⟩
  physical := by
    intro y c hLoc
    by_cases hSome : (sc.env.lookup y).isSome = true
    · simp only [hSome, ↓reduceIte] at hLoc
      obtain ⟨j, hFound, hGet⟩ := image.physical hLoc
      have hNe : j ≠ idx := by
        intro hEq; subst hEq
        exact disjoint y hSome (findFVar?_inj_name hFound found)
      exact ⟨j, hFound, (write.2 hNe).trans hGet⟩
    · simp [hSome] at hLoc

/-- Extend `AddrMap` inside a `LocalImage` without changing locals. -/
def LocalImage.mono {m m' : AddrMap} {sc : Spec.Scope .bits32}
    {fn : Fir.Wasm.Function} {ls : Wasm.Locals}
    (image : LocalImage m sc (fun _ => True) fn ls)
    (ext : m.Extends m') :
    LocalImage m' sc (fun _ => True) fn ls where
  locals := image.locals
  shape := image.shape
  reads := fun _ hGet =>
    let ⟨c, hLoc, hRel⟩ := image.reads trivial hGet
    ⟨c, hLoc, hRel.mono ext⟩
  physical := image.physical

/-- Both scalar local-kind alignment AND non-`UInt8` local-kind alignment on a
dynamic `Spec.Scope`. -/
def ScopeKindsAligned (localKinds : LocalKinds) (sc : Spec.Scope .bits32) : Prop :=
  ScalarKindAligned localKinds sc ∧
  ∀ x ref, sc.get x = .ok (.object ref) → findLocalKind? localKinds x ≠ some .uint8

theorem scopeKindsAligned_boundScope {localKinds : LocalKinds} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {v v' : Spec.Value .bits32} {t : ImpureType}
    (prev : ScopeKindsAligned localKinds sc)
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hChecked : Spec.checkedValue v t = .ok v')
    (hScal : ∀ s, ImpureType.ofExpr? d.type = some (.scalar s) →
      findLocalKind? localKinds d.fvarId = some (scalarKind s).abiKind)
    (hNonU8 : ∀ t', ImpureType.ofExpr? d.type = some t' → t' ≠ .scalar .uint8 →
      findLocalKind? localKinds d.fvarId ≠ some .uint8) :
    ScopeKindsAligned localKinds (Spec.boundScope sc d.fvarId v') := by
  have hMatch : ∀ s, v' = .scalar s → t = .scalar s.type := by
    intro s hEq; subst hEq
    unfold Spec.checkedValue at hChecked
    split at hChecked
    · obtain ⟨_, _, hC⟩ := Spec.bind_ok hChecked; cases hC
    · obtain ⟨_, hE, hC⟩ := Spec.bind_ok hChecked
      cases hC
      have hM := Spec.ensure_ok hE
      simp only [Spec.Value.matchesType] at hM
      cases t with
      | scalar st =>
          congr 1
          exact scalarType_eq_of_impure_beq hM
      | _ => cases hM
  have hObjNotU8 : ∀ ref, v' = .object ref → t ≠ .scalar .uint8 := by
    intro ref hEq hT; subst hEq; subst hT
    unfold Spec.checkedValue at hChecked
    have hF : (ImpureType.scalar .uint8 == .erased || ImpureType.scalar .uint8 == .void) = false := rfl
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hChecked
    obtain ⟨_, hE, hC⟩ := Spec.bind_ok hChecked
    have hV : v = .object ref := Except.ok.inj hC
    subst hV
    have hM := Spec.ensure_ok hE
    cases ref with
    | tagged _ _ =>
        simp only [Spec.Value.matchesType] at hM
        exact absurd hM (by decide)
    | heap _ =>
        simp only [Spec.Value.matchesType] at hM
        exact absurd hM (by decide)
  constructor
  · intro x sv hGet
    simp only [Spec.boundScope, Spec.Scope.get, List.lookup] at hGet
    cases hEq : (x == d.fvarId) with
    | true =>
        simp only [hEq, Spec.need, Except.ok.injEq] at hGet
        have hFVar : x = d.fvarId := fvar_eq_of_beq hEq
        subst x
        have hT := hMatch sv hGet
        rw [hT] at hTy
        exact hScal sv.type hTy
    | false =>
        simp only [hEq] at hGet
        exact prev.1 x sv hGet
  · intro x ref hGet
    simp only [Spec.boundScope, Spec.Scope.get, List.lookup] at hGet
    cases hEq : (x == d.fvarId) with
    | true =>
        simp only [hEq, Spec.need, Except.ok.injEq] at hGet
        have hFVar : x = d.fvarId := fvar_eq_of_beq hEq
        subst x
        exact hNonU8 t hTy (hObjNotU8 ref hGet)
    | false =>
        simp only [hEq] at hGet
        exact prev.2 x ref hGet

/-- Unpacking `Spec.bindParams` on a list of `(param, value)` pairs. -/
private theorem bindParams_list_eq {base env' : Spec.Env .bits32}
    {ps : Array (LCNF.Param .impure)} {vs : Array (Spec.Value .bits32)}
    (hBind : Spec.bindParams base ps vs = .ok env') :
    ps.size = vs.size ∧
    ∃ pairs : List (LCNF.Param .impure × Spec.Value .bits32),
      pairs = ps.toList.zip vs.toList ∧
      ((∀ p ∈ ps.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void) →
        (env' = pairs.reverse.map (fun q => (q.1.fvarId, q.2)) ++ base ∧
         ∀ q ∈ pairs, ∃ t, ImpureType.ofExpr? q.1.type = some t ∧
           Spec.checkedValue q.2 t = .ok q.2)) := by
  obtain ⟨hSz, hTyped⟩ := Spec.RC.bindParams_typed hBind
  refine ⟨hSz, ps.toList.zip vs.toList, rfl, ?_⟩
  intro hKept
  have hChecked : ∀ q ∈ ps.toList.zip vs.toList,
      ∃ t, ImpureType.ofExpr? q.1.type = some t ∧ Spec.checkedValue q.2 t = .ok q.2 := by
    intro q hq
    obtain ⟨t, w, hTy, hChk⟩ := hTyped q hq
    have hSame : w = q.2 := by
      obtain ⟨hNeE, hNeV⟩ := hKept q.1 (List.of_mem_zip hq).1 t hTy
      unfold Spec.checkedValue at hChk
      have hFalse : (t == .erased || t == .void) = false := by
        cases t <;> first | rfl | exact False.elim (hNeE rfl) | exact False.elim (hNeV rfl)
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte] at hChk
      obtain ⟨_, _, hOk⟩ := Spec.bind_ok hChk
      cases hOk; rfl
    subst hSame
    exact ⟨t, hTy, hChk⟩
  have hInputs : Spec.RC.Inputs ps.toList vs.toList := by
    have go : ∀ (pl : List (LCNF.Param .impure)) (vl : List (Spec.Value .bits32)),
        pl.length = vl.length →
        (∀ q ∈ pl.zip vl, ∃ t, ImpureType.ofExpr? q.1.type = some t ∧ Spec.checkedValue q.2 t = .ok q.2) →
        Spec.RC.Inputs pl vl := by
      intro pl
      induction pl with
      | nil => intro vl hL _; cases vl with | nil => exact .nil | cons _ _ => simp at hL
      | cons p ps' ih =>
          intro vl hL hC
          cases vl with
          | nil => simp at hL
          | cons v vs' =>
              obtain ⟨t, hTy, hChk⟩ := hC (p, v) (List.mem_cons_self ..)
              exact .cons hTy hChk (ih vs' (by simpa using hL)
                (fun q hq => hC q (List.mem_cons_of_mem _ hq)))
    exact go ps.toList vs.toList (by simpa using hSz) hChecked
  have hEqBind := hInputs.bindAt base
  have hEnvEq : env' = (Spec.RC.pairs ps.toList vs.toList).reverse ++ base :=
    Except.ok.inj (hBind.symm.trans hEqBind)
  refine ⟨?_, hChecked⟩
  rw [Spec.RC.pairs, ← List.map_reverse] at hEnvEq
  exact hEnvEq

/-- Execute a compiled `jmp` argument load + reverse `localSet` sequence on the
structured Wasm machine, producing updated locals `out` matching `bindParams`
while preserving all outer variables disjoint from `jd.params`. -/
private theorem exec_jump_args_and_sets
    {src : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {jd : LCNF.FunDecl .impure} {j : FVarId} {args : Array Spec.Arg}
    {sc : Spec.Scope .bits32} {jcEnv env' : Spec.Env .bits32}
    {jcJoins : List (FVarId × Spec.Join .bits32)}
    {argVals : Array (Spec.Value .bits32)}
    {code : List Fir.Wasm.Instruction} {prog outer : Wasm.Program}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {am : AddrMap} {time : Nat}
    {frames : List StructuredWasmFrame}
    (foundJ : findJoinPoint? ctx.joins j = some jd)
    (keptParams : ∀ p ∈ jd.params.toList, ∀ t,
      ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void)
    (paramsNodup : (jd.params.toList.map (·.fvarId.name)).Nodup)
    (disjJcEnv : ∀ y, (jcEnv.lookup y).isSome → ∀ p ∈ jd.params.toList, y.name ≠ p.fvarId.name)
    (hArgs : args.mapM sc.arg = .ok argVals)
    (hBind : Spec.bindParams jcEnv jd.params argVals = .ok env')
    (compiled : compileJump ctx j args = .ok code)
    (emitted : instructions src fn labels code = .ok prog)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (jcImage : LocalImage am ⟨jcEnv, jcJoins, sc.result⟩ (fun _ => True) fn ls)
    (empty : ls.values = [])
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (prog ++ outer), frames⟩) :
    ∃ (out : Wasm.Locals) (depth : Nat) (steps : Nat),
      findLabel? labels j = some depth ∧
      out.values = [] ∧
      out.params.length = ls.params.length ∧
      out.locals.length = ls.locals.length ∧
      (∀ idx, (∀ p ∈ jd.params.toList, findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some idx) →
        out.get idx = ls.get idx) ∧
      Nonempty (LocalImage am ⟨env', jcJoins, sc.result⟩ (fun _ => True) fn out) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + steps) =
        .inr ⟨store, .running out (.br depth :: outer), frames⟩ := by
  obtain ⟨hSz, pairs, rfl, hBindInfo⟩ := bindParams_list_eq hBind
  obtain ⟨hEnvEq, hCheckedPairs⟩ := hBindInfo keptParams
  -- Decompose `compileJump`
  unfold compileJump at compiled
  rw [foundJ] at compiled
  have hArgsSz : args.size = argVals.size := by
    have hMap := hArgs
    rw [Array.mapM_eq_mapM_toList] at hMap
    cases hL : args.toList.mapM sc.arg with
    | error _ => simp [hL, Functor.map, Except.map] at hMap
    | ok aList =>
        simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hMap
        have goLen : ∀ {α β : Type} (f : α → Spec.Exec β) (xs : List α) (ys : List β),
            xs.mapM f = .ok ys → xs.length = ys.length := by
          intro α β f xs
          induction xs with
          | nil => intro ys h; cases h; rfl
          | cons x xs' ih =>
              intro ys h
              simp only [List.mapM_cons] at h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              obtain ⟨ys', hR, hE⟩ := Spec.bind_ok h
              cases hE; simp [ih ys' hR]
        have hEqL := goLen sc.arg args.toList aList hL
        have hArrSz : argVals.size = aList.length := by rw [← hMap]; simp
        simpa [hArrSz] using hEqL
  have hArityFalse : (args.size != jd.params.size) = false := by
    simp [hArgsSz, hSz]
  simp only [hArityFalse, Bool.false_eq_true, ↓reduceIte] at compiled
  rw [← Array.foldlM_toList] at compiled
  obtain ⟨argInstrs, hArgFold, hEqCode⟩ := Concrete.validator_bind_ok compiled
  simp only [pure, Except.pure, Except.ok.injEq] at hEqCode
  subst code
  -- Split `instructions` into `(argProg ++ setProg) ++ brProg`
  obtain ⟨preProg, brProg, hPreEmit, hBrEmit, rfl⟩ := split_program emitted
  obtain ⟨argProg, setProg, hArgEmit, hSetEmit, rfl⟩ := split_program hPreEmit
  -- Extract `br` depth
  simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at hBrEmit
  cases hDepth : findLabel? labels j with
  | none => simp [hDepth, throw] at hBrEmit
  | some depth =>
      simp only [hDepth, Except.ok.injEq] at hBrEmit
      subst brProg
      -- Relate `args.toList` and `argVals.toList`
      have hArgsList : args.toList.mapM sc.arg = .ok argVals.toList := by
        rw [← Array.toList_mapM, hArgs]; rfl
      -- Build concrete values and push instructions for each `(param, arg, val)` triple
      have hPush : ∀ (pl : List (LCNF.Param .impure)) (al : List Spec.Arg)
          (vl : List (Spec.Value .bits32)) (acc : List Fir.Wasm.Instruction)
          (res : List Fir.Wasm.Instruction),
          pl.length = al.length →
          al.mapM sc.arg = .ok vl →
          (pl.zip al).foldlM (fun instructions pair => do
            let expected ← checkedJoinParamKind jd pair.fst
            let (argument, actual) ←
              match pair.snd, expected with
              | .erased, .object => pure ([Instruction.i32Const .object 0], AbiKind.object)
              | arg@(.fvar fvarId), .object =>
                  let compiled@(_, actual) ← compileArg ctx arg
                  if actual == AbiKind.tobject && guardedObjectJoinParam jd pair.fst then
                    pure ([Instruction.localGetObject fvarId], AbiKind.object)
                  else
                    pure compiled
              | arg, _ => compileArg ctx arg
            unless actual.leanCompatible expected do
              throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
            return instructions ++ argument) acc = .ok res →
          ∃ (suffix : List Fir.Wasm.Instruction) (cs : List ConcreteValue),
            res = acc ++ suffix ∧
            cs.length = pl.length ∧
            List.Forall₂ (SpecValueRel am) cs vl ∧
            ∀ (pSuf pRest : Wasm.Program),
              instructions src fn labels suffix = .ok pSuf →
              ∀ (stk : List Wasm.Value),
                atTime (returnMachine cache trap target.wasmModule hosts.env)
                  ⟨store, .running { ls with values := stk } (pSuf ++ pRest), frames⟩ cs.length =
                .inr ⟨store, .running
                  { ls with values := (cs.map (fun c => physicalOfLane c.toLaneValue)).reverse ++ stk }
                  pRest, frames⟩ := by
        intro pl
        induction pl with
        | nil =>
            intro al vl acc res hLen hMap hFold
            cases al with
            | nil =>
                cases vl with
                | nil =>
                    cases hFold
                    exact ⟨[], [], by simp, rfl, .nil, fun pSuf pRest hE stk => by
                      simp [instructions, pure, Except.pure] at hE; subst pSuf; rfl⟩
                | cons _ _ => simp [List.mapM, List.mapM.loop, pure, Except.pure] at hMap
            | cons _ _ => simp at hLen
        | cons p ps' ih =>
            intro al vl acc res hLen hMap hFold
            cases al with
            | nil => simp at hLen
            | cons a as' =>
                rw [List.mapM_cons] at hMap
                obtain ⟨v, hArgV, hMap⟩ := Spec.bind_ok hMap
                obtain ⟨vs', hMapRest, hEqV⟩ := Spec.bind_ok hMap
                cases hEqV
                rw [List.zip_cons_cons, List.foldlM_cons] at hFold
                obtain ⟨mid, hMid, hFoldRest⟩ := Concrete.validator_bind_ok hFold
                obtain ⟨expected, _, hMid⟩ := Concrete.validator_bind_ok hMid
                -- Extract single instruction `argInstr` and concrete value `c`
                have hOne : ∃ (argInstr : Fir.Wasm.Instruction) (c : ConcreteValue),
                    mid = acc ++ [argInstr] ∧
                    SpecValueRel am c v ∧
                    ∀ (wInstr : Wasm.Instruction),
                      instruction src fn labels argInstr = .ok wInstr →
                      ∀ (stk : List Wasm.Value) (pRest : Wasm.Program) (k : Nat),
                        returnMachine cache trap target.wasmModule hosts.env k
                          ⟨store, .running { ls with values := stk } (wInstr :: pRest), frames⟩ =
                        .inr ⟨store, .running
                          { ls with values := physicalOfLane c.toLaneValue :: stk }
                          pRest, frames⟩ := by
                  have hDone : ∀ (ins : Fir.Wasm.Instruction) (actual : AbiKind),
                      (if actual.leanCompatible expected = true then
                          (pure (acc ++ [ins]) : Except CompileError (List Instruction))
                        else do
                          let _ ← (throw (CompileError.malformed
                            "jump argument is not Lean-compatible with its join parameter ABI") :
                            Except CompileError PUnit)
                          pure (acc ++ [ins])) = .ok mid →
                      mid = acc ++ [ins] := by
                    intro ins actual hIf
                    split at hIf
                    · simp only [pure, Except.pure, Except.ok.injEq] at hIf; exact hIf.symm
                    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hIf
                  have hErasedStep : ∀ k0, v = .erased →
                      mid = acc ++ [.i32Const k0 0] →
                      ∃ argInstr c, mid = acc ++ [argInstr] ∧ SpecValueRel am c v ∧
                        ∀ wInstr, instruction src fn labels argInstr = .ok wInstr →
                          ∀ stk pRest k,
                            returnMachine cache trap target.wasmModule hosts.env k
                              ⟨store, .running { ls with values := stk } (wInstr :: pRest), frames⟩ =
                            .inr ⟨store, .running
                              { ls with values := physicalOfLane c.toLaneValue :: stk }
                              pRest, frames⟩ := by
                    intro k0 hV hM
                    subst hV
                    refine ⟨.i32Const k0 0, .word32 Word32.zero, hM, .erased, ?_⟩
                    intro wInstr hI stk pRest k
                    simp only [instruction, pure, Except.pure, Except.ok.injEq] at hI
                    subst wInstr
                    simp [returnMachine, targetStepWithTerminal, hostedAtomic,
                      Wasm.execOne.eq_def, ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
                  have hFVarStep : ∀ (y : FVarId) (isObj : Bool),
                      sc.get y = .ok v →
                      mid = acc ++ [if isObj then .localGetObject y else .localGet y] →
                      ∃ argInstr c, mid = acc ++ [argInstr] ∧ SpecValueRel am c v ∧
                        ∀ wInstr, instruction src fn labels argInstr = .ok wInstr →
                          ∀ stk pRest k,
                            returnMachine cache trap target.wasmModule hosts.env k
                              ⟨store, .running { ls with values := stk } (wInstr :: pRest), frames⟩ =
                            .inr ⟨store, .running
                              { ls with values := physicalOfLane c.toLaneValue :: stk }
                              pRest, frames⟩ := by
                    intro y isObj hGet hM
                    obtain ⟨c, hLoc, hRel⟩ := image.reads trivial hGet
                    obtain ⟨idx, hFound, hPhys⟩ := image.physical hLoc
                    refine ⟨if isObj then .localGetObject y else .localGet y, c, hM, hRel, ?_⟩
                    intro wInstr hI stk pRest k
                    cases isObj with
                    | true =>
                        simp only [↓reduceIte, instruction, hFound, pure, Except.pure, Except.ok.injEq] at hI
                        subst wInstr
                        have hGetStk : Wasm.Locals.get { ls with values := stk } idx =
                            some (physicalOfLane c.toLaneValue) := hPhys
                        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                          Wasm.execOne.eq_def, hGetStk]
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, instruction, hFound, pure, Except.pure,
                          Except.ok.injEq] at hI
                        subst wInstr
                        have hGetStk : Wasm.Locals.get { ls with values := stk } idx =
                            some (physicalOfLane c.toLaneValue) := hPhys
                        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                          Wasm.execOne.eq_def, hGetStk]
                  dsimp only at hMid
                  cases a with
                  | type _ h => nomatch h
                  | erased =>
                      simp only [Spec.Scope.arg, Except.ok.injEq] at hArgV
                      cases expected with
                      | object =>
                          exact hErasedStep .object hArgV.symm (hDone (.i32Const .object 0) .object hMid)
                      | _ =>
                          obtain ⟨⟨c0, act0⟩, hCA, hBr⟩ := Concrete.validator_bind_ok hMid
                          simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hCA
                          obtain ⟨rfl, rfl⟩ := hCA
                          exact hErasedStep .erased hArgV.symm (hDone (.i32Const .erased 0) .erased hBr)
                  | fvar y =>
                      simp only [Spec.Scope.arg] at hArgV
                      cases expected with
                      | object =>
                          obtain ⟨⟨c0, act0⟩, hCA, hBr⟩ := Concrete.validator_bind_ok hMid
                          simp only [compileArg] at hCA
                          cases hF : findLocalKind? ctx.localKinds y with
                          | none => simp [hF] at hCA
                          | some fk =>
                              simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hCA
                              obtain ⟨rfl, rfl⟩ := hCA
                              split at hBr
                              · exact hFVarStep y true hArgV (hDone (.localGetObject y) .object hBr)
                              · exact hFVarStep y false hArgV (hDone (.localGet y) fk hBr)
                      | _ =>
                          obtain ⟨⟨c0, act0⟩, hCA, hBr⟩ := Concrete.validator_bind_ok hMid
                          simp only [compileArg] at hCA
                          cases hF : findLocalKind? ctx.localKinds y with
                          | none => simp [hF] at hCA
                          | some fk =>
                              simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hCA
                              obtain ⟨rfl, rfl⟩ := hCA
                              exact hFVarStep y false hArgV (hDone (.localGet y) fk hBr)
                obtain ⟨argInstr, c, rfl, hRelC, hStep1⟩ := hOne
                obtain ⟨sufRest, csRest, hResEq, hLenCs, hRelRest, hRunRest⟩ :=
                  ih as' vs' (acc ++ [argInstr]) res (by simpa using hLen) hMapRest hFoldRest
                refine ⟨argInstr :: sufRest, c :: csRest, by simpa [List.append_assoc] using hResEq,
                  by simp [hLenCs], .cons hRelC hRelRest, ?_⟩
                intro pSuf pRest hEmit stk
                simp only [instructions, bind, Except.bind, pure, Except.pure] at hEmit
                cases hI1 : instruction src fn labels argInstr with
                | error _ => simp [hI1] at hEmit
                | ok wInstr =>
                    simp only [hI1] at hEmit
                    cases hI2 : instructions src fn labels sufRest with
                    | error _ => simp [hI2] at hEmit
                    | ok pSufRest =>
                        simp only [hI2, Except.ok.injEq] at hEmit
                        subst pSuf
                        have hFirst : atTime (returnMachine cache trap target.wasmModule hosts.env)
                            ⟨store, .running { ls with values := stk } (wInstr :: (pSufRest ++ pRest)), frames⟩ 1 =
                            .inr ⟨store, .running
                              { ls with values := physicalOfLane c.toLaneValue :: stk }
                              (pSufRest ++ pRest), frames⟩ := by
                          rw [atTime_succ, atTime_zero]
                          exact hStep1 wInstr hI1 stk (pSufRest ++ pRest) 0
                        have hTail := hRunRest pSufRest pRest hI2 (physicalOfLane c.toLaneValue :: stk)
                        have hComb := atTime_add_of_returnMachine hFirst hTail
                        simpa [Nat.add_comm, List.reverse_cons, List.append_assoc] using hComb
      have hZipEq : (jd.params.zip args).toList = jd.params.toList.zip args.toList := by
        simp [Array.toList_zip]
      rw [hZipEq] at hArgFold
      obtain ⟨argSuf, cs, hArgSufEq, hLenCs, hRelCs, hRunArgs⟩ :=
        hPush jd.params.toList args.toList argVals.toList [] argInstrs
          (by simpa [hArgsSz] using hSz) hArgsList hArgFold
      simp only [List.nil_append] at hArgSufEq
      subst argInstrs
      -- Run the argument push instructions from `time`
      have hTargetShape : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
          .inr ⟨store, .running { ls with values := [] } (argProg ++ (setProg ++ (.br depth :: outer))), frames⟩ := by
        have hLsEq : ({ ls with values := [] } : Wasm.Locals) = ls := by cases ls; simp_all
        simpa [hLsEq, List.append_assoc] using targetAt
      have hAfterArgs := atTime_add_of_returnMachine hTargetShape
        (hRunArgs argProg (setProg ++ (.br depth :: outer)) hArgEmit [])
      simp only [List.append_nil] at hAfterArgs
      -- Now run the reverse `localSet` sequence popping `(cs.map phys).reverse` into `jd.params.toList.reverse`
      have hPops : ∀ (pl : List (LCNF.Param .impure)) (csl : List ConcreteValue)
          (cur : Wasm.Locals) (sProg : Wasm.Program) (t : Nat) (remStack : List Wasm.Value),
          pl.length = csl.length →
          (pl.map (·.fvarId.name)).Nodup →
          fn.params.size + fn.locals.size = cur.params.length + cur.locals.length →
          instructions src fn labels (pl.map fun p => Instruction.localSet p.fvarId) = .ok sProg →
          atTime (returnMachine cache trap target.wasmModule hosts.env) initial t =
            .inr ⟨store, .running
              { cur with values := csl.map (fun c => physicalOfLane c.toLaneValue) ++ remStack }
              (sProg ++ (.br depth :: outer)), frames⟩ →
          ∃ out : Wasm.Locals,
            out.values = remStack ∧
            out.params.length = cur.params.length ∧
            out.locals.length = cur.locals.length ∧
            (∀ idx, (∀ p ∈ pl, findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some idx) →
              out.get idx = cur.get idx) ∧
            (∀ p c, (p, c) ∈ pl.zip csl →
              ∃ idx, findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId = some idx ∧
                out.get idx = some (physicalOfLane c.toLaneValue)) ∧
            atTime (returnMachine cache trap target.wasmModule hosts.env) initial (t + pl.length) =
              .inr ⟨store, .running out (.br depth :: outer), frames⟩ := by
        intro pl
        induction pl with
        | nil =>
            intro csl cur sProg t remStack hLen _ _ hEmit hAt
            cases csl with
            | nil =>
                simp [instructions, pure, Except.pure] at hEmit
                subst sProg
                exact ⟨{ cur with values := remStack }, rfl, rfl, rfl,
                  fun _ _ => rfl, by simp, by simpa using hAt⟩
            | cons _ _ => simp at hLen
        | cons p ps' ih =>
            intro csl cur sProg t remStack hLen hNodup hShape hEmit hAt
            cases csl with
            | nil => simp at hLen
            | cons c cs' =>
                simp only [List.map_cons, List.nodup_cons] at hNodup
                simp only [List.map_cons, instructions, instruction, bind, Except.bind, pure, Except.pure] at hEmit
                cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId with
                | none => simp [hIdx, throw] at hEmit
                | some idx =>
                    simp only [hIdx] at hEmit
                    cases hRestEmit : instructions src fn labels (ps'.map fun q => Instruction.localSet q.fvarId) with
                    | error _ => simp [hRestEmit] at hEmit
                    | ok sRest =>
                        simp only [hRestEmit, Except.ok.injEq] at hEmit
                        subst sProg
                        have hLt : idx < cur.params.length + cur.locals.length := by
                          rw [← hShape]
                          simpa using findFVar?_lt_length hIdx
                        let curWith := { cur with values := physicalOfLane c.toLaneValue ::
                          (cs'.map (fun x : ConcreteValue => physicalOfLane x.toLaneValue) ++ remStack) }
                        obtain ⟨midLs, hSetOk⟩ := locals_set?_exists (locals := curWith)
                          (value := physicalOfLane c.toLaneValue) hLt
                        have hLens := locals_lengths_of_set? hSetOk
                        have hUpd := localUpdate_of_set? hSetOk
                        have hStepSet : atTime (returnMachine cache trap target.wasmModule hosts.env)
                            initial (t + 1) =
                            .inr ⟨store, .running
                              { midLs with values := cs'.map (fun x : ConcreteValue => physicalOfLane x.toLaneValue) ++ remStack }
                              (sRest ++ (.br depth :: outer)), frames⟩ := by
                          rw [atTime_succ, hAt]
                          simp only [List.map_cons, List.cons_append, returnMachine, targetStepWithTerminal,
                            hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def]
                          have hSetEq : (Wasm.Locals.mk cur.params cur.locals
                              (physicalOfLane c.toLaneValue ::
                                (cs'.map (fun x : ConcreteValue => physicalOfLane x.toLaneValue) ++ remStack))).set?
                              idx (physicalOfLane c.toLaneValue) = some midLs := hSetOk
                          rw [hSetEq]
                        obtain ⟨out, hVals, hPL, hLL, hPres, hSetAll, hDone⟩ :=
                          ih cs' midLs sRest (t + 1) remStack (by simpa using hLen) hNodup.2
                            (by rw [hLens.1, hLens.2]; exact hShape) hRestEmit hStepSet
                        refine ⟨out, hVals, hPL.trans hLens.1, hLL.trans hLens.2, ?_, ?_, ?_⟩
                        · intro k hAvoid
                          have hNeIdx : k ≠ idx := by
                            intro hEq; subst hEq
                            exact hAvoid p (List.mem_cons_self ..) hIdx
                          exact (hPres k (fun q hq => hAvoid q (List.mem_cons_of_mem _ hq))).trans
                            (hUpd.2 hNeIdx)
                        · intro q cq hMem
                          rcases List.mem_cons.mp hMem with hHead | hTail
                          · injection hHead with hQ hC; subst hQ; subst hC
                            refine ⟨idx, hIdx, ?_⟩
                            have hNotInTail : ∀ r ∈ ps',
                                findFVar? (fn.params.toList ++ fn.locals.toList) r.fvarId ≠ some idx := by
                              intro r hr hRIdx
                              have hSame := findFVar?_inj_name hRIdx hIdx
                              exact hNodup.1 (List.mem_map.mpr ⟨r, hr, hSame⟩)
                            exact (hPres idx hNotInTail).trans hUpd.1
                          · exact hSetAll q cq hTail
                        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDone
      have hRevNodup : (jd.params.toList.reverse.map (·.fvarId.name)).Nodup := by
        rw [List.map_reverse]; exact List.nodup_reverse.mpr paramsNodup
      have hMapRev : (cs.map (fun c => physicalOfLane c.toLaneValue)).reverse =
          cs.reverse.map (fun c => physicalOfLane c.toLaneValue) := by
        rw [List.map_reverse]
      rw [hMapRev] at hAfterArgs
      obtain ⟨out, hOutVals, hOutPL, hOutLL, hOutPres, hOutSet, hAtBr⟩ :=
        hPops jd.params.toList.reverse cs.reverse ls setProg (time + cs.length) []
          (by simp [hLenCs]) hRevNodup image.shape hSetEmit (by simpa using hAfterArgs)
      -- Build `LocalImage am ⟨env', jcJoins, sc.result⟩ (fun _ => True) fn out`
      have hRelLen : cs.length = argVals.toList.length := hRelCs.length_eq
      have hZipLen : jd.params.toList.length = argVals.toList.length := by
        rw [← hLenCs, hRelLen]
      -- Build the concrete lookup function for `out`
      let paramMap : List (FVarId × ConcreteValue) :=
        (jd.params.toList.zip cs).reverse.map fun q => (q.1.fvarId, q.2)
      have hParamLookup : ∀ (x : FVarId) (v : Spec.Value .bits32),
          ((jd.params.toList.zip argVals.toList).reverse.map fun q => (q.1.fvarId, q.2)).lookup x = some v →
          ∃ c, paramMap.lookup x = some c ∧ SpecValueRel am c v ∧
            ∃ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx ∧
              out.get idx = some (physicalOfLane c.toLaneValue) := by
        have goLk : ∀ (pl : List (LCNF.Param .impure)) (cl : List ConcreteValue) (vl : List (Spec.Value .bits32)),
            pl.length = cl.length →
            List.Forall₂ (SpecValueRel am) cl vl →
            (∀ p c, (p, c) ∈ pl.zip cl →
              ∃ idx, findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId = some idx ∧
                out.get idx = some (physicalOfLane c.toLaneValue)) →
            ∀ x v, ((pl.zip vl).map fun q => (q.1.fvarId, q.2)).lookup x = some v →
              ∃ c, ((pl.zip cl).map fun q => (q.1.fvarId, q.2)).lookup x = some c ∧
                SpecValueRel am c v ∧
                ∃ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx ∧
                  out.get idx = some (physicalOfLane c.toLaneValue) := by
          intro pl
          induction pl with
          | nil => intro cl vl _ _ _ x v h; simp at h
          | cons p ps' ih =>
              intro cl vl hLen hRel hSet x v hLk
              cases cl with
              | nil => simp at hLen
              | cons c cs' =>
                  cases hRel with
                  | cons hR hR' =>
                      simp only [List.zip_cons_cons, List.map_cons, List.lookup] at hLk ⊢
                      cases hEq : (x == p.fvarId) with
                      | true =>
                          simp only [hEq, Option.some.injEq] at hLk
                          subst v
                          have hXEq : x = p.fvarId := fvar_eq_of_beq hEq
                          subst hXEq
                          exact ⟨c, rfl, hR, hSet p c (List.mem_cons_self ..)⟩
                      | false =>
                          simp only [hEq] at hLk ⊢
                          exact ih cs' _ (by simpa using hLen) hR'
                            (fun q cq hm => hSet q cq (List.mem_cons_of_mem _ hm)) x v hLk
        have hZipRev1 : (jd.params.toList.zip argVals.toList).reverse =
            jd.params.toList.reverse.zip argVals.toList.reverse :=
          list_zip_reverse hZipLen
        have hZipRev2 : (jd.params.toList.zip cs).reverse =
            jd.params.toList.reverse.zip cs.reverse :=
          list_zip_reverse hLenCs.symm
        intro x v hLk
        rw [hZipRev1] at hLk
        dsimp only [paramMap]
        rw [hZipRev2]
        exact goLk jd.params.toList.reverse cs.reverse argVals.toList.reverse
          (by simp [hLenCs]) (List.forall₂_reverse_iff.mpr hRelCs) hOutSet x v hLk
      have hLookupAppend : ∀ {α : Type} (l1 l2 : List (FVarId × α)) (x : FVarId),
          (l1 ++ l2).lookup x = match l1.lookup x with | some v => some v | none => l2.lookup x := by
        intro α l1 l2 x
        induction l1 with
        | nil => rfl
        | cons p ps ih =>
            simp only [List.cons_append, List.lookup]
            cases (x == p.1) <;> [exact ih; rfl]
      have hOutImg : LocalImage am ⟨env', jcJoins, sc.result⟩ (fun _ => True) fn out := {
        locals := fun y =>
          match paramMap.lookup y with
          | some c => some c
          | none => if (jcEnv.lookup y).isSome then jcImage.locals y else none
        shape := by rw [hOutPL, hOutLL]; exact image.shape
        reads := by
          intro y v _ hGet
          simp only [Spec.Scope.get, hEnvEq, hLookupAppend] at hGet
          cases hP : ((jd.params.toList.zip argVals.toList).reverse.map fun q => (q.1.fvarId, q.2)).lookup y with
          | some v' =>
              simp only [hP, Spec.need, Except.ok.injEq] at hGet
              subst v'
              obtain ⟨c, hPM, hRel, _⟩ := hParamLookup y v hP
              exact ⟨c, by simp [hPM], hRel⟩
          | none =>
              simp only [hP] at hGet
              have hPMNone : paramMap.lookup y = none := by
                cases hM : paramMap.lookup y with
                | none => rfl
                | some c =>
                    exfalso
                    have hIn := mem_of_lookup_fvar_eq_some hM
                    obtain ⟨q, hQMem, hQEq⟩ := List.mem_map.mp hIn
                    have hPIn : q.1 ∈ jd.params.toList :=
                      (List.of_mem_zip (List.mem_reverse.mp hQMem)).1
                    have hName : q.1.fvarId = y := congrArg Prod.fst hQEq
                    have hSomeV : ((jd.params.toList.zip argVals.toList).reverse.map
                        fun r => (r.1.fvarId, r.2)).lookup y ≠ none := by
                      have hMemIdx : ∃ w, (y, w) ∈ ((jd.params.toList.zip argVals.toList).reverse.map
                          fun r => (r.1.fvarId, r.2)) := by
                        obtain ⟨k, hK, hEq⟩ := List.getElem_of_mem hPIn
                        have hK2 : k < argVals.toList.length := by omega
                        refine ⟨argVals.toList[k], List.mem_map.mpr ⟨(jd.params.toList[k], argVals.toList[k]),
                          List.mem_reverse.mpr ?_, by simp [hEq, hName]⟩⟩
                        exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_zip]; omega, by simp [List.getElem_zip]⟩
                      obtain ⟨w, hw⟩ := hMemIdx
                      intro hNone
                      have hNoMem : ∀ {α : Type} (l : List (FVarId × α)),
                          l.lookup y = none → ∀ v, (y, v) ∉ l := by
                        intro α l
                        induction l with
                        | nil => intro _ _ h; cases h
                        | cons p ps ih =>
                            intro hl v hm
                            simp only [List.lookup] at hl
                            rcases List.mem_cons.mp hm with rfl | hm'
                            · simp [fvar_beq_self] at hl
                            · cases hEq : (y == p.1) with
                              | true => simp [hEq] at hl
                              | false => simp only [hEq] at hl; exact ih hl v hm'
                      exact hNoMem _ hNone w hw
                    exact hSomeV hP
              have hJcSome : (jcEnv.lookup y).isSome = true := by
                unfold Spec.need at hGet
                cases hJ : jcEnv.lookup y <;> simp [hJ] at hGet ⊢
              obtain ⟨c, hLoc, hRel⟩ := jcImage.reads trivial hGet
              exact ⟨c, by simp [hPMNone, hJcSome, hLoc], hRel⟩
        physical := by
          intro y c hLoc
          cases hPM : paramMap.lookup y with
          | some c' =>
              simp only [hPM, Option.some.injEq] at hLoc
              subst c'
              have hIn := mem_of_lookup_fvar_eq_some hPM
              obtain ⟨q, hQMem, hQEq⟩ := List.mem_map.mp hIn
              have hZipRev2 : (jd.params.toList.zip cs).reverse =
                  jd.params.toList.reverse.zip cs.reverse := list_zip_reverse hLenCs.symm
              rw [hZipRev2] at hQMem
              obtain ⟨idx, hF, hG⟩ := hOutSet q.1 q.2 hQMem
              have hY : q.1.fvarId = y := congrArg Prod.fst hQEq
              have hC : q.2 = c := congrArg Prod.snd hQEq
              rw [hY] at hF
              rw [hC] at hG
              exact ⟨idx, hF, hG⟩
          | none =>
              simp only [hPM] at hLoc
              by_cases hJcSome : (jcEnv.lookup y).isSome = true
              · simp only [hJcSome, ↓reduceIte] at hLoc
                obtain ⟨idx, hF, hG⟩ := jcImage.physical hLoc
                refine ⟨idx, hF, ?_⟩
                have hNotParam : ∀ p ∈ jd.params.toList.reverse,
                    findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some idx := by
                  intro p hp hPIdx
                  have hSame := findFVar?_inj_name hF hPIdx
                  exact disjJcEnv y hJcSome p (List.mem_reverse.mp hp) hSame
                exact (hOutPres idx hNotParam).trans hG
              · simp [hJcSome] at hLoc
      }
      refine ⟨out, depth, cs.length + jd.params.toList.reverse.length, rfl, hOutVals,
        hOutPL, hOutLL, ?_, ⟨hOutImg⟩, ?_⟩
      · intro idx hAvoid
        exact hOutPres idx (fun p hp => hAvoid p (List.mem_reverse.mp hp))
      · rw [← Nat.add_assoc]; exact hAtBr

/-! ### `refCtor` step execution with arbitrary enclosing frames -/

private theorem refCtor_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {n time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {tail : Spec.Code}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {program outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {store : Wasm.Store Host}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (ctor : d.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), frames⟩) :
    (∃ v out mem am' idx,
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := [] } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧
      HeapRel tables next.rt.heap mem am' ∧
      (WithinCharge store.host.runtime.heap rt.heap → WithinCharge mem next.rt.heap) ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some idx ∧
      (∃ cv, SpecValueRel am' cv v ∧
        LocalUpdate ls out idx (physicalOfLane cv.toLaneValue)) ∧
      out.params.length = ls.params.length ∧
      out.locals.length = ls.locals.length ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + (raw.size + 2)) = .inr ⟨replaceHeap store mem, .running out outer, frames⟩) ∨
    (∃ (failAt : Nat) (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
          initial failAt),
      (WithinCharge store.host.runtime.heap rt.heap →
        ¬ (heapBase + heapBytes next.rt.heap ≤ wordModulus)) ∧
      witness.stepIndex = failAt ∧
      classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness)) := by
  by_cases room :
      store.host.runtime.heap.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤
        wordModulus
  · left
    obtain ⟨xs, fields, kinds, result, callId, index, fits, size, arity, count, words,
      called, post, state, _, load⟩ :=
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap
        target hosts store outer frames
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
    let alloc := Spec.alloc rt.heap (.ctor (newCtor info xs))
    have heapEq : next.rt.heap = alloc.1 := by rw [state]
    obtain ⟨mem, a, ok⟩ := spec_allocCtor_eq_ok_of_capacity heap.constructors info fields.toArray
      fits ref (by simpa using arity) room
    obtain ⟨h', v, am', eval, ext, heap', val⟩ :=
      heap.alloc_ctor fits (by simpa using arity) size words ok
    rw [ite_eq_left ref] at eval
    cases eval
    have spent := heap.ctor_spent fits ref (by simpa using arity) ok
    have invoke := alloc_return count ok result
    obtain ⟨idx, out, found, update, pars, locals, values, _, times⟩ :=
      call_set (args := fieldValues fields) hostedAtomic (fun s => s.host.runtime.trace)
        (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
        adapted resolved post (hf := allocCtorFn info kinds result) rfl
        (by simp [RuntimeOp.signature, fieldValues, count]) rfl invoke ls image.shape
        (fun _ => rfl) outer frames
    have atCall := load initial time targetAt
    have done := times initial (time + raw.size) atCall
    rw [show time + raw.size + 2 = time + (raw.size + 2) by omega] at done
    let img' := image.assign found ext val update pars locals
    refine ⟨alloc.2, out, mem, am', idx, ?_, ?_, ext, ?_, ?_, found, ⟨.word32 a, val, update⟩,
      pars, locals, ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩, values, done⟩
    · rw [state]
    · rw [heapEq]; exact persistentPreserved_alloc
    · rw [heapEq]; exact heap'
    · intro budget
      unfold WithinCharge at budget ⊢
      have cost : (ConstructorLayout.ofInfo info).allocationBytes ≤
          objectBytes (.ctor (newCtor info xs)) := by
        have same : (ConstructorLayout.ofInfo info).allocationBytes =
            cellBytes (.ctor (newCtor info xs)) := by
          simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, size, Concrete.target,
            Nat.add_assoc]
        rw [same]
        exact cellBytes_le _
      rw [spent, heapEq, heapBytes_alloc]
      omega
  · right
    have posAlloc : 0 < (ConstructorLayout.ofInfo info).allocationBytes := by
      simp [ConstructorLayout.ofInfo, align8, headerBytes]; omega
    have lack : wordModulus - store.host.runtime.heap.heapCursor <
        (ConstructorLayout.ofInfo info).allocationBytes := by omega
    have prior := finitePath_of_atTime_returnMachine targetAt
    obtain ⟨xs, fields, kinds, result, callId, index, fits, size, arity, count, words,
      called, post, state, _, load⟩ :=
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap
        target hosts store outer frames
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨cut, classified, stopped, _⟩ :=
      constructor_exhaustion (observe := viewEvents id) (isAtomic := hostedAtomic)
        (terminal := readReturn cache) (fallback := trap)
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl) adapted resolved heap lack
        prior targetAt
    refine ⟨time + raw.size, allocWitness store (time + raw.size) info lack, cut, ?_, rfl,
      classified, ⟨_, load initial time targetAt⟩, stopped⟩
    intro budget fitsRoom
    unfold WithinCharge at budget
    have heapEq : next.rt.heap = (Spec.alloc rt.heap (.ctor (newCtor info xs))).1 := by rw [state]
    have cost : (ConstructorLayout.ofInfo info).allocationBytes ≤
        objectBytes (.ctor (newCtor info xs)) := by
      have same : (ConstructorLayout.ofInfo info).allocationBytes =
          cellBytes (.ctor (newCtor info xs)) := by
        simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, size, Concrete.target,
          Nat.add_assoc]
      rw [same]
      exact cellBytes_le _
    rw [heapEq, heapBytes_alloc] at fitsRoom
    omega

/-! ## Section 3: Continuation-passing `FrameStack` and `ResetReuseBody.run_or_exhaust` -/

/-- The execution outcome from a matched `(rt, store, am)` state: either
matched termination at `.ret` or a genuine heap-exhaustion `ValidCut`. -/
def RunOutcome (tables : ClosureTables) (mod : Spec.Module) (entry : Name)
    (input : SourceInput) (oracle : Spec.ExternalOracle .bits32)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
    (initial : StructuredWasmState Host)
    (rt : Spec.Runtime .bits32) (store : Wasm.Store Host) (am : AddrMap) : Prop :=
  (∃ finalN finalTime finalRt v c am' finalStore,
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) finalN = .inr ⟨.ret v, [], finalRt⟩ ∧
    finalRt.trace = input.rt.trace ∧ finalRt.world = input.rt.world ∧
    finalRt.globals = input.rt.globals ∧
    PersistentPreserved rt.heap finalRt.heap ∧
    am.Extends am' ∧
    HeapRel tables finalRt.heap finalStore.host.runtime.heap am' ∧
    SpecValueRel am' c v ∧
    finalStore.host.runtime.trace = store.host.runtime.trace ∧
    finalStore.host.runtime.world = store.host.runtime.world ∧
    atTime (returnMachine cache trap target.wasmModule hosts.env) initial finalTime =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨finalStore.host.runtime.heap, cache finalStore⟩, c⟩)) ∨
  (∃ (failAt : Nat) (witness : ExhaustionWitness)
      (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
        initial failAt),
    (WithinCharge store.host.runtime.heap rt.heap →
      ¬ (∀ k s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) k = .inr s →
        heapBytes s.rt.heap ≤ floorBytes)) ∧
    witness.stepIndex = failAt ∧
    classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
      .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
    (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
    atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
      .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness))

theorem RunOutcome.prepend {tables : ClosureTables} {mod : Spec.Module} {entry : Name}
    {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial : StructuredWasmState Host}
    {rt rt' : Spec.Runtime .bits32} {store store' : Wasm.Store Host} {am am' : AddrMap}
    (pers : PersistentPreserved rt.heap rt'.heap)
    (ext : am.Extends am')
    (trEq : store'.host.runtime.trace = store.host.runtime.trace)
    (wEq : store'.host.runtime.world = store.host.runtime.world)
    (chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
      WithinCharge store'.host.runtime.heap rt'.heap)
    (next : RunOutcome tables mod entry input oracle cache trap target hosts initial rt' store' am') :
    RunOutcome tables mod entry input oracle cache trap target hosts initial rt store am := by
  rcases next with
    ⟨fN, fT, fRt, v, c, am'', fStore, fSrc, fTr, fW, fGl, fPers, ext', fHeap, fVal, fSTr, fSW, fTerm⟩ |
    ⟨fAt, wit, cut, noRoom, idxEq, cls, live, stop⟩
  · exact .inl ⟨fN, fT, fRt, v, c, am'', fStore, fSrc, fTr, fW, fGl,
      persistentPreserved_trans pers fPers, ext.trans ext', fHeap, fVal,
      fSTr.trans trEq, fSW.trans wEq, by rw [trEq, wEq] at fTerm; exact fTerm⟩
  · exact .inr ⟨fAt, wit, cut, fun b => noRoom (chargeKeep b), idxEq,
      by rw [trEq, wEq] at cls; exact cls, live, by rw [trEq, wEq] at stop; exact stop⟩

/- Every `cases` in `body` has any `.default` arm only as its last
alternative (guaranteed by `Spec.Check.normalized` on every checked module). -/
mutual

def BodyDefaultLast : Spec.Code → Prop
  | .return _ | .jmp _ _ | .unreach _ => True
  | .let _ tail | .oset _ _ _ tail | .uset _ _ _ tail | .sset _ _ _ _ _ tail
  | .setTag _ _ tail | .inc _ _ _ _ tail | .dec _ _ _ _ _ tail | .del _ tail =>
      BodyDefaultLast tail
  | .jp jd k => BodyDefaultLast jd.value ∧ BodyDefaultLast k
  | .cases cs => AltsDefaultLast cs.alts.toList
  | .fun _ _ h => nomatch h
termination_by c => sizeOf c
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases jd; simp_wf; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; omega
    | rcases cs with ⟨_, _, _, ⟨alts⟩⟩; simp_all [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega

def AltsDefaultLast : List (LCNF.Alt .impure) → Prop
  | [] => True
  | .default arm :: rest => rest = [] ∧ BodyDefaultLast arm
  | .ctorAlt _ arm :: rest => BodyDefaultLast arm ∧ AltsDefaultLast rest
  | .alt _ _ _ h :: _ => nomatch h
termination_by xs => sizeOf xs
decreasing_by
  all_goals (simp_wf; try omega)

end

mutual

private theorem altsDefaultLast_of_normalized {g : Spec.Check.Context}
    {alts : List (LCNF.Alt .impure)} {seen : List Nat} {x : FVarId} {fb : Option Nat}
    (hNorm : Spec.Check.normalized.go g seen alts = true)
    (hAlts : Spec.Check.alternatives g x fb alts = .ok ()) :
    AltsDefaultLast alts := by
  match alts with
  | [] => simp [AltsDefaultLast]
  | .alt _ _ _ h :: _ => nomatch h
  | .default arm :: rest =>
      simp only [Spec.Check.normalized.go, List.isEmpty_iff] at hNorm
      subst rest
      unfold Spec.Check.alternatives at hAlts
      have hArm : ∃ g', Spec.Check.code g' arm = .ok () := by
        cases fb with
        | none =>
            obtain ⟨_, hC, _⟩ := Concrete.validator_bind_ok hAlts
            exact ⟨g, hC⟩
        | some n =>
            obtain ⟨_, hC, _⟩ := Concrete.validator_bind_ok hAlts
            exact ⟨g.branch x n false, hC⟩
      obtain ⟨g', hC⟩ := hArm
      simp only [AltsDefaultLast]
      exact ⟨trivial, bodyDefaultLast_of_check hC⟩
  | .ctorAlt info arm :: rest =>
      simp only [Spec.Check.normalized.go, Bool.and_eq_true] at hNorm
      unfold Spec.Check.alternatives at hAlts
      obtain ⟨_, hC, hRest⟩ := Concrete.validator_bind_ok hAlts
      simp only [AltsDefaultLast]
      exact ⟨bodyDefaultLast_of_check hC, altsDefaultLast_of_normalized hNorm.2 hRest⟩
termination_by sizeOf alts
decreasing_by
  all_goals (simp_wf; try omega)

theorem bodyDefaultLast_of_check {g : Spec.Check.Context} {body : Spec.Code}
    (hCheck : Spec.Check.code g body = .ok ()) :
    BodyDefaultLast body := by
  match body with
  | .return _ | .jmp _ _ | .unreach _ => simp [BodyDefaultLast]
  | .fun _ _ h => nomatch h
  | .let d tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      exact bodyDefaultLast_of_check hTail
  | .oset _ _ _ tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      exact bodyDefaultLast_of_check hTail
  | .uset _ _ _ tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      exact bodyDefaultLast_of_check hTail
  | .sset _ _ _ _ _ tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      exact bodyDefaultLast_of_check hTail
  | .setTag _ _ tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      exact bodyDefaultLast_of_check hTail
  | .inc _ _ _ _ tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      exact bodyDefaultLast_of_check hTail
  | .dec _ _ _ _ count tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      cases count with
      | none => exact bodyDefaultLast_of_check hCheck
      | some m =>
          obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
          exact bodyDefaultLast_of_check hTail
  | .del _ tail =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hTail⟩ := Concrete.validator_bind_ok hCheck
      simp only [BodyDefaultLast]
      exact bodyDefaultLast_of_check hTail
  | .jp ⟨fvar, bName, jpParams, jpTy, jpVal⟩ k =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨gBody, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk, Fir.LeanIR.CoreBodies.funDecl_params_mk] at hCheck
      simp only [BodyDefaultLast, Fir.LeanIR.CoreBodies.funDecl_value_mk]
      cases hV : Spec.Check.code gBody jpVal with
      | ok _ =>
          simp only [hV, bind, Except.bind, pure, Except.pure] at hCheck
          exact ⟨bodyDefaultLast_of_check hV, bodyDefaultLast_of_check hCheck⟩
      | error first =>
          simp only [hV] at hCheck
          cases hR : Spec.Check.resetParams jpParams with
          | false => simp [hR, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hCheck
          | true =>
              simp only [hR, ↓reduceIte] at hCheck
              cases hPs : jpParams.toList with
              | nil => simp [hPs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hCheck
              | cons x xs =>
                  cases xs with
                  | nil => simp [hPs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hCheck
                  | cons b ys =>
                      cases ys with
                      | cons _ _ => simp [hPs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hCheck
                      | nil =>
                          simp only [hPs] at hCheck
                          cases hV2 : Spec.Check.code { gBody with tokens := (b.fvarId, x.fvarId) :: gBody.tokens } jpVal with
                          | error _ => simp [hV2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hCheck
                          | ok _ =>
                              simp only [hV2, bind, Except.bind, pure, Except.pure] at hCheck
                              exact ⟨bodyDefaultLast_of_check hV2, bodyDefaultLast_of_check hCheck⟩
  | .cases ⟨typeName, resTy, discr, ⟨alts⟩⟩ =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := Concrete.validator_bind_ok hCheck
      obtain ⟨_, hReq, hAlts⟩ := Concrete.validator_bind_ok hCheck
      have hNorm : Spec.Check.normalized g alts = true := by
        unfold Spec.Check.requireThat at hReq
        split at hReq
        · rename_i hB; simp only [Bool.and_eq_true, Fir.LeanIR.CoreBodies.cases_alts_mk] at hB; exact hB.2
        · cases hReq
      simp only [Fir.LeanIR.CoreBodies.cases_alts_mk, Fir.LeanIR.CoreBodies.cases_discr_mk] at hAlts
      simp only [BodyDefaultLast, Fir.LeanIR.CoreBodies.cases_alts_mk]
      exact altsDefaultLast_of_normalized hNorm hAlts
termination_by sizeOf body
decreasing_by
  all_goals (simp_wf; try omega)

end

/-- Predicate stating that every binder in `binders` is name-disjoint from
all variables present in every enclosing join-point captured environment on the
frame stack. -/
def EnvDisjoint (env : Spec.Env .bits32) (binders : List FVarId) : Prop :=
  ∀ y, (env.lookup y).isSome → ∀ b ∈ binders, y.name ≠ b.name

/-- Every join-point identifier already in `scJoins` is name-disjoint from
every binder in `binders`. -/
def JoinsDisjoint (scJoins : List (FVarId × Spec.Join .bits32)) (binders : List FVarId) : Prop :=
  ∀ k, (scJoins.lookup k).isSome → ∀ b ∈ binders, k.name ≠ b.name

/-- Structured continuation-passing invariant matching the Wasm label stack
against source `sc.joins`, defined by structural recursion on `frames` so
each join frame can carry its own continuation over strictly shorter stacks. -/
def FrameStack
    (tables : ClosureTables) (mod : Spec.Module) (entry : Name)
    (input : SourceInput) (oracle : Spec.ExternalOracle .bits32)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (src : Fir.Wasm.Module) (target : AdaptedModule)
    (hosts : FirTalos.Concrete.ResolvedHosts) (fn : Fir.Wasm.Function)
    (initial : StructuredWasmState Host) (resTy : Option ImpureType)
    (vctx : Fir.Wasm.CheckContext) :
    LabelContext → List (FVarId × Spec.Join .bits32) →
    List StructuredWasmFrame → Wasm.Locals → AddrMap →
    List FVarId → List Fir.Wasm.LabelTarget → List FVarId → Prop
  | labels, scJoins, [], _, _, _, vLabels, _ =>
      labels = [] ∧ scJoins = [] ∧ vLabels = []
  | labels, scJoins, f :: frames, ls, am, binders, vLabels, brs =>
      (∃ rest outerLabels outerBrs,
        f = .label 0 [] rest ∧
        labels = none :: outerLabels ∧
        (∀ l ∈ brs, l ∈ outerBrs) ∧
        FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
          outerLabels scJoins frames ls am binders vLabels outerBrs) ∨
      (∃ (outerLabels : LabelContext) (outerJoins : List (FVarId × Spec.Join .bits32))
          (outerBinders : List FVarId) (outerVLabels : List Fir.Wasm.LabelTarget)
          (outerBrs : List FVarId)
          (jd : LCNF.FunDecl .impure) (jcEnv : Spec.Env .bits32)
          (bodyProg jpOuter : Wasm.Program) (sBlock : Fir.Wasm.OperandStack)
          (bodyCode : List Fir.Wasm.Instruction),
        f = .label 0 [] (bodyProg ++ jpOuter) ∧
        labels = some jd.fvarId :: outerLabels ∧
        scJoins = (jd.fvarId, ⟨jd, jcEnv, outerJoins⟩) :: outerJoins ∧
        vLabels = { fvarId := jd.fvarId, stack? := some sBlock } :: outerVLabels ∧
        FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
          outerLabels outerJoins frames ls am outerBinders outerVLabels outerBrs ∧
        (∀ x ∈ binders, x ∈ outerBinders) ∧
        (∀ p ∈ jd.params.toList, p.fvarId ∈ outerBinders) ∧
        (∀ x ∈ ImpureHygiene.codeBinders jd.value, x ∈ outerBinders) ∧
        (∀ l ∈ brs, l.name = jd.fvarId.name ∨ l ∈ outerBrs) ∧
        (∀ p ∈ jd.params.toList, ∀ t,
          ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void) ∧
        (jd.params.toList.map (·.fvarId.name)).Nodup ∧
        (∀ y, (jcEnv.lookup y).isSome → ∀ p ∈ jd.params.toList, y.name ≠ p.fvarId.name) ∧
        EnvDisjoint jcEnv binders ∧
        Nonempty (LocalImage am ⟨jcEnv, outerJoins, resTy⟩ (fun _ => True) fn ls) ∧
        ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) ⟨jcEnv, outerJoins, resTy⟩ ∧
        (∀ p ∈ jd.params.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
          findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId = some (scalarKind s).abiKind) ∧
        (∀ p ∈ jd.params.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .scalar .uint8 →
          findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some .uint8) ∧
        (∀ p ∈ jd.params.toList, ∀ y ∈ ImpureHygiene.codeBinders jd.value,
          p.fvarId.name ≠ y.name) ∧
        EnvDisjoint jcEnv (ImpureHygiene.codeBinders jd.value) ∧
        ((∃ l ∈ brs, l.name = jd.fvarId.name) →
          ∃ s fl, Fir.Wasm.checkInstructions { vctx with labels := outerVLabels } (some s) bodyCode = .ok fl ∧
            (∀ l ∈ fl.branches, l ∈ outerBrs)) ∧
        (∀ {n' time' rt' store' am' ls' env' sB flB},
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) n' =
            .inr ⟨.code ⟨env', outerJoins, resTy⟩ jd.value, [], rt'⟩ →
          rt'.trace = input.rt.trace → rt'.world = input.rt.world →
          rt'.globals = input.rt.globals →
          LocalImage am' ⟨env', outerJoins, resTy⟩ (fun _ => True) fn ls' →
          ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) ⟨env', outerJoins, resTy⟩ →
          EnvDisjoint env' (ImpureHygiene.codeBinders jd.value) →
          ls'.values = [] →
          HeapRel tables rt'.heap store'.host.runtime.heap am' →
          store'.host.closureDescriptors = tables.descriptors →
          clearFailure store' = store' →
          FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
            outerLabels outerJoins frames ls' am' (ImpureHygiene.codeBinders jd.value) outerVLabels flB.branches →
          Fir.Wasm.checkInstructions { vctx with labels := outerVLabels } (some sB) bodyCode = .ok flB →
          atTime (returnMachine cache trap target.wasmModule hosts.env) initial time' =
            .inr ⟨store', .running ls' (bodyProg ++ jpOuter), frames⟩ →
          RunOutcome tables mod entry input oracle cache trap target hosts initial rt' store' am'))

theorem FrameStack.nil {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx ls am binders brs} :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      [] [] [] ls am binders [] brs :=
  ⟨rfl, rfl, rfl⟩

theorem FrameStack.iff {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls am binders vLabels brs outerBrs rest}
    (subBrs : ∀ l ∈ brs, l ∈ outerBrs)
    (outer : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels outerBrs) :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      (none :: labels) scJoins (.label 0 [] rest :: frames) ls am binders vLabels brs :=
  .inl ⟨rest, labels, outerBrs, rfl, rfl, subBrs, outer⟩

theorem FrameStack.join {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls am binders outerBinders vLabels brs outerBrs}
    {jd : LCNF.FunDecl .impure} {jcEnv : Spec.Env .bits32}
    {bodyProg jpOuter : Wasm.Program} {sBlock : Fir.Wasm.OperandStack}
    {bodyCode : List Fir.Wasm.Instruction}
    (outer : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am outerBinders vLabels outerBrs)
    (subBinders : ∀ x ∈ binders, x ∈ outerBinders)
    (paramsSub : ∀ p ∈ jd.params.toList, p.fvarId ∈ outerBinders)
    (bodySub : ∀ x ∈ ImpureHygiene.codeBinders jd.value, x ∈ outerBinders)
    (passBrs : ∀ l ∈ brs, l.name = jd.fvarId.name ∨ l ∈ outerBrs)
    (keptParams : ∀ p ∈ jd.params.toList, ∀ t,
      ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void)
    (paramsNodup : (jd.params.toList.map (·.fvarId.name)).Nodup)
    (disjParams : ∀ y, (jcEnv.lookup y).isSome → ∀ p ∈ jd.params.toList, y.name ≠ p.fvarId.name)
    (disjBinders : EnvDisjoint jcEnv binders)
    (jcImage : LocalImage am ⟨jcEnv, scJoins, resTy⟩ (fun _ => True) fn ls)
    (jcKinds : ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) ⟨jcEnv, scJoins, resTy⟩)
    (paramScal : ∀ p ∈ jd.params.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
      findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId = some (scalarKind s).abiKind)
    (paramNonU8 : ∀ p ∈ jd.params.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .scalar .uint8 →
      findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some .uint8)
    (bodyEnvDisj : ∀ p ∈ jd.params.toList, ∀ y ∈ ImpureHygiene.codeBinders jd.value,
      p.fvarId.name ≠ y.name)
    (jcBodyDisj : EnvDisjoint jcEnv (ImpureHygiene.codeBinders jd.value))
    (bodyFlowOfCaught : (∃ l ∈ brs, l.name = jd.fvarId.name) →
      ∃ s fl, Fir.Wasm.checkInstructions { vctx with labels := vLabels } (some s) bodyCode = .ok fl ∧
        (∀ l ∈ fl.branches, l ∈ outerBrs))
    (ihBody : ∀ {n' time' rt' store' am' ls' env' sB flB},
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n' =
        .inr ⟨.code ⟨env', scJoins, resTy⟩ jd.value, [], rt'⟩ →
      rt'.trace = input.rt.trace → rt'.world = input.rt.world →
      rt'.globals = input.rt.globals →
      LocalImage am' ⟨env', scJoins, resTy⟩ (fun _ => True) fn ls' →
      ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) ⟨env', scJoins, resTy⟩ →
      EnvDisjoint env' (ImpureHygiene.codeBinders jd.value) →
      ls'.values = [] →
      HeapRel tables rt'.heap store'.host.runtime.heap am' →
      store'.host.closureDescriptors = tables.descriptors →
      clearFailure store' = store' →
      FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
        labels scJoins frames ls' am' (ImpureHygiene.codeBinders jd.value) vLabels flB.branches →
      Fir.Wasm.checkInstructions { vctx with labels := vLabels } (some sB) bodyCode = .ok flB →
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial time' =
        .inr ⟨store', .running ls' (bodyProg ++ jpOuter), frames⟩ →
      RunOutcome tables mod entry input oracle cache trap target hosts initial rt' store' am') :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      (some jd.fvarId :: labels)
      ((jd.fvarId, ⟨jd, jcEnv, scJoins⟩) :: scJoins)
      (.label 0 [] (bodyProg ++ jpOuter) :: frames) ls am binders
      ({ fvarId := jd.fvarId, stack? := some sBlock } :: vLabels) brs :=
  .inr ⟨labels, scJoins, outerBinders, vLabels, outerBrs, jd, jcEnv, bodyProg, jpOuter, sBlock, bodyCode,
    rfl, rfl, rfl, rfl, outer, subBinders, paramsSub, bodySub, passBrs, keptParams, paramsNodup,
    disjParams, disjBinders, ⟨jcImage⟩, jcKinds, paramScal, paramNonU8, bodyEnvDisj, jcBodyDisj,
    bodyFlowOfCaught, ihBody⟩

private theorem FrameStack.labelsOnly {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls am binders vLabels brs}
    (fs : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels brs) :
    LabelsOnly frames := by
  induction frames generalizing labels scJoins binders vLabels brs with
  | nil => intro f hf; cases hf
  | cons f frames ih =>
      rcases fs with ⟨rest, _, _, rfl, _, _, outer⟩ |
        ⟨_, _, _, _, _, _, _, bodyProg, jpOuter, _, _, rfl, _, _, _, outer, _⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨rest, rfl⟩
        · exact ih outer g hg'
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨bodyProg ++ jpOuter, rfl⟩
        · exact ih outer g hg'

private theorem FrameStack.shrinkBrs {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls am binders vLabels brs1 brs2}
    (sub : ∀ l ∈ brs2, l ∈ brs1)
    (fs : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels brs1) :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels brs2 := by
  cases frames with
  | nil => exact fs
  | cons f frames =>
      rcases fs with ⟨rest, oL, oB, rfl, rfl, subBrs, outer⟩ |
        ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer, subB, pSub,
          bSub, passBrs, kp, nd, dp, db, img, kds, ps, pn, bed, jbd, bf, ihB⟩
      · exact .inl ⟨rest, oL, oB, rfl, rfl, fun l hl => subBrs l (sub l hl), outer⟩
      · exact .inr ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer,
          subB, pSub, bSub, fun l hl => passBrs l (sub l hl), kp, nd, dp, db, img, kds, ps, pn,
          bed, jbd, fun ⟨l, hl, hEq⟩ => bf ⟨l, sub l hl, hEq⟩, ihB⟩

private theorem FrameStack.shrinkBinders {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls am b1 b2 vLabels brs}
    (sub : ∀ x ∈ b2, x ∈ b1)
    (fs : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am b1 vLabels brs) :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am b2 vLabels brs := by
  induction frames generalizing labels scJoins b1 b2 vLabels brs with
  | nil => exact fs
  | cons f frames ih =>
      rcases fs with ⟨rest, oL, oB, rfl, rfl, subBrs, outer⟩ |
        ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer, subB, pSub,
          bSub, passBrs, kp, nd, dp, db, img, kds, ps, pn, bed, jbd, bf, ihB⟩
      · exact .inl ⟨rest, oL, oB, rfl, rfl, subBrs, ih sub outer⟩
      · exact .inr ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer,
          fun x hx => subB x (sub x hx), pSub, bSub, passBrs, kp, nd, dp,
          fun y hy b hb => db y hy b (sub b hb), img, kds, ps, pn, bed, jbd, bf, ihB⟩

private theorem FrameStack.mono {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls am am' binders vLabels brs}
    (ext : am.Extends am')
    (fs : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels brs) :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am' binders vLabels brs := by
  induction frames generalizing labels scJoins binders vLabels brs with
  | nil => exact fs
  | cons f frames ih =>
      rcases fs with ⟨rest, oL, oB, rfl, rfl, subBrs, outer⟩ |
        ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer, subB, pSub,
          bSub, passBrs, kp, nd, dp, db, ⟨img⟩, kds, ps, pn, bed, jbd, bf, ihB⟩
      · exact .inl ⟨rest, oL, oB, rfl, rfl, subBrs, ih outer⟩
      · exact .inr ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl,
          ih outer, subB, pSub, bSub, passBrs, kp, nd, dp, db, ⟨img.mono ext⟩, kds, ps, pn,
          bed, jbd, bf, ihB⟩

private theorem FrameStack.updateLocal {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls out am am' x idx val binders restBinders vLabels brs}
    (ext : am.Extends am')
    (found : findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx)
    (xIn : x ∈ binders)
    (restSub : ∀ y ∈ restBinders, y ∈ binders)
    (write : LocalUpdate ls out idx val)
    (pars : out.params.length = ls.params.length)
    (locals : out.locals.length = ls.locals.length)
    (fs : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels brs) :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames out am' restBinders vLabels brs := by
  induction frames generalizing labels scJoins binders restBinders vLabels brs with
  | nil => exact fs
  | cons f frames ih =>
      rcases fs with ⟨rest, oL, oB, rfl, rfl, subBrs, outer⟩ |
        ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer, subB, pSub,
          bSub, passBrs, kp, nd, dp, db, ⟨img⟩, kds, ps, pn, bed, jbd, bf, ihB⟩
      · exact .inl ⟨rest, oL, oB, rfl, rfl, subBrs, ih xIn restSub outer⟩
      · exact .inr ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl,
          ih (subB x xIn) (fun y hy => hy) outer,
          fun y hy => subB y (restSub y hy), pSub, bSub, passBrs, kp, nd, dp,
          fun y hy b hb => db y hy b (restSub b hb),
          ⟨img.preserve_of_update ext found (fun y hy => db y hy x xIn) write pars locals⟩,
          kds, ps, pn, bed, jbd, bf, ihB⟩

/-- Updating a set of join-parameter locals preserves `FrameStack` for every
outer frame whose captured environment is disjoint from those parameters. -/
private theorem FrameStack.updateMany {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls out am binders vLabels brs}
    {ps : List (LCNF.Param .impure)}
    (psSub : ∀ p ∈ ps, p.fvarId ∈ binders)
    (pres : ∀ idx, (∀ p ∈ ps, findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some idx) →
      out.get idx = ls.get idx)
    (pars : out.params.length = ls.params.length)
    (locals : out.locals.length = ls.locals.length)
    (fs : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels brs) :
    FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames out am binders vLabels brs := by
  induction frames generalizing labels scJoins binders vLabels brs with
  | nil => exact fs
  | cons f frames ih =>
      rcases fs with ⟨rest, oL, oB, rfl, rfl, subBrs, outer⟩ |
        ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer, subB, pSub,
          bSub, passBrs, kp, nd, dp, db, ⟨img⟩, kds, psS, pn, bed, jbd, bf, ihB⟩
      · exact .inl ⟨rest, oL, oB, rfl, rfl, subBrs, ih psSub outer⟩
      · refine .inr ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl,
          ih (fun p hp => subB p.fvarId (psSub p hp)) outer,
          subB, pSub, bSub, passBrs, kp, nd, dp, db, ⟨?_⟩, kds, psS, pn, bed, jbd, bf, ihB⟩
        exact {
          locals := fun y => if (jcEnv.lookup y).isSome then img.locals y else none
          shape := by rw [pars, locals]; exact img.shape
          reads := fun {y v} _ hGet => by
            have hSome : (jcEnv.lookup y).isSome = true := by
              unfold Spec.Scope.get Spec.need at hGet
              cases hL : jcEnv.lookup y <;> simp [hL] at hGet ⊢
            obtain ⟨c, hL, hR⟩ := img.reads trivial hGet
            exact ⟨c, by simp [hSome, hL], hR⟩
          physical := fun {y c} hLoc => by
            by_cases hSome : (jcEnv.lookup y).isSome = true
            · simp only [hSome, ↓reduceIte] at hLoc
              obtain ⟨idx, hF, hG⟩ := img.physical hLoc
              refine ⟨idx, hF, (pres idx ?_).trans hG⟩
              intro p hp hPIdx
              exact db y hSome p.fvarId (psSub p hp) (findFVar?_inj_name hF hPIdx)
            · simp [hSome] at hLoc
        }

private theorem FrameStack.lookupJoin {tables mod entry input oracle cache trap src target hosts fn
    initial resTy vctx labels scJoins frames ls am binders vLabels brs}
    {j : FVarId} {jc : Spec.Join .bits32}
    (fs : FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
      labels scJoins frames ls am binders vLabels brs)
    (hLk : scJoins.lookup j = some jc)
    (hInBr : j ∈ brs) :
    ∃ (prefixFrames outerFrames : List StructuredWasmFrame)
      (outerLabels : LabelContext) (outerBinders : List FVarId)
      (outerVLabels : List Fir.Wasm.LabelTarget) (outerBrs : List FVarId)
      (bodyProg jpOuter : Wasm.Program) (bodyCode : List Fir.Wasm.Instruction)
      (sB : Fir.Wasm.OperandStack) (flB : Fir.Wasm.Flow),
      findLabel? labels j = some prefixFrames.length ∧
      LabelsOnly prefixFrames ∧
      frames = prefixFrames ++ .label 0 [] (bodyProg ++ jpOuter) :: outerFrames ∧
      (∀ p ∈ jc.decl.params.toList, p.fvarId ∈ outerBinders) ∧
      (∀ x ∈ ImpureHygiene.codeBinders jc.decl.value, x ∈ outerBinders) ∧
      (∀ p ∈ jc.decl.params.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void) ∧
      (jc.decl.params.toList.map (·.fvarId.name)).Nodup ∧
      (∀ y, (jc.env.lookup y).isSome → ∀ p ∈ jc.decl.params.toList, y.name ≠ p.fvarId.name) ∧
      (∀ p ∈ jc.decl.params.toList, ∀ y ∈ ImpureHygiene.codeBinders jc.decl.value, p.fvarId.name ≠ y.name) ∧
      EnvDisjoint jc.env (ImpureHygiene.codeBinders jc.decl.value) ∧
      Nonempty (LocalImage am ⟨jc.env, jc.joins, resTy⟩ (fun _ => True) fn ls) ∧
      ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) ⟨jc.env, jc.joins, resTy⟩ ∧
      (∀ p ∈ jc.decl.params.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId = some (scalarKind s).abiKind) ∧
      (∀ p ∈ jc.decl.params.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .scalar .uint8 →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some .uint8) ∧
      Fir.Wasm.checkInstructions { vctx with labels := outerVLabels } (some sB) bodyCode = .ok flB ∧
      (∀ l ∈ flB.branches, l ∈ outerBrs) ∧
      FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
        outerLabels jc.joins outerFrames ls am outerBinders outerVLabels outerBrs ∧
      (∀ {n' time' rt' store' am' ls' env' sB' flB'},
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) n' =
          .inr ⟨.code ⟨env', jc.joins, resTy⟩ jc.decl.value, [], rt'⟩ →
        rt'.trace = input.rt.trace → rt'.world = input.rt.world →
        rt'.globals = input.rt.globals →
        LocalImage am' ⟨env', jc.joins, resTy⟩ (fun _ => True) fn ls' →
        ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) ⟨env', jc.joins, resTy⟩ →
        EnvDisjoint env' (ImpureHygiene.codeBinders jc.decl.value) →
        ls'.values = [] →
        HeapRel tables rt'.heap store'.host.runtime.heap am' →
        store'.host.closureDescriptors = tables.descriptors →
        clearFailure store' = store' →
        FrameStack tables mod entry input oracle cache trap src target hosts fn initial resTy vctx
          outerLabels jc.joins outerFrames ls' am'
          (ImpureHygiene.codeBinders jc.decl.value) outerVLabels flB'.branches →
        Fir.Wasm.checkInstructions { vctx with labels := outerVLabels } (some sB') bodyCode = .ok flB' →
        atTime (returnMachine cache trap target.wasmModule hosts.env) initial time' =
          .inr ⟨store', .running ls' (bodyProg ++ jpOuter), outerFrames⟩ →
        RunOutcome tables mod entry input oracle cache trap target hosts initial rt' store' am') := by
  induction frames generalizing labels scJoins binders vLabels brs with
  | nil =>
      obtain ⟨_, rfl, _⟩ := fs
      simp at hLk
  | cons f frames ih =>
      rcases fs with ⟨rest, oL, oB, rfl, rfl, subBrs, outer⟩ |
        ⟨oL, oJ, oBd, oVL, oB, jd, jcEnv, bP, jO, sB, bC, rfl, rfl, rfl, rfl, outer, subB, pSub,
          bSub, passBrs, kp, nd, dp, db, img, kds, ps, pn, bed, jbd, bf, ihB⟩
      · obtain ⟨pf, of, oL', oBd', oVL', oB', bP, jO, bC, sB, flB, hFL, hLbl, hFr, hPSub, hBSub,
          hKP, hND, hDP, hBED, hJBD, hImg, hKds, hPS, hPN, hBF, hBFSub, hOuter, hIH⟩ :=
          ih outer hLk (subBrs j hInBr)
        refine ⟨.label 0 [] rest :: pf, of, oL', oBd', oVL', oB', bP, jO, bC, sB, flB, ?_, ?_, ?_,
          hPSub, hBSub, hKP, hND, hDP, hBED, hJBD, hImg, hKds, hPS, hPN, hBF, hBFSub, hOuter, hIH⟩
        · simp [findLabel?, hFL]
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨rest, rfl⟩
          · exact hLbl g hg'
        · simp [hFr]
      · simp only [List.lookup] at hLk
        cases hEq : (j == jd.fvarId) with
        | true =>
            simp only [hEq, Option.some.injEq] at hLk
            subst jc
            have hJ : j = jd.fvarId := fvar_eq_of_beq hEq
            have hName : (jd.fvarId.name == j.name) = true := by rw [hJ]; simp
            obtain ⟨sB', flB, hBF, hBFSub⟩ := bf ⟨j, hInBr, by rw [hJ]⟩
            refine ⟨[], frames, oL, oBd, oVL, oB, bP, jO, bC, sB', flB,
              by simp [findLabel?, hName], (fun _ h => by cases h), rfl,
              pSub, bSub, kp, nd, dp, bed, jbd, img, kds, ps, pn, hBF, hBFSub, outer, ihB⟩
        | false =>
            simp only [hEq] at hLk
            have hNeName : j.name ≠ jd.fvarId.name := by
              intro hN
              have hFVar : j = jd.fvarId := by
                cases j with
                | mk n1 =>
                    cases jd with
                    | mk f1 _ _ _ _ =>
                        cases f1 with
                        | mk n2 => dsimp only at hN; exact congrArg FVarId.mk hN
              rw [hFVar, fvar_beq_self] at hEq; cases hEq
            have hNameFalse : (jd.fvarId.name == j.name) = false :=
              beq_eq_false_iff_ne.mpr (Ne.symm hNeName)
            have hInOuter : j ∈ oB := by
              rcases passBrs j hInBr with hSame | hOut
              · exact False.elim (hNeName hSame)
              · exact hOut
            obtain ⟨pf, of, oL', oBd', oVL', oB', bP', jO', bC', sB', flB', hFL, hLbl, hFr, hPSub, hBSub,
              hKP, hND, hDP, hBED, hJBD, hImg, hKds, hPS, hPN, hBF, hBFSub, hOuter, hIH⟩ :=
              ih outer hLk hInOuter
            refine ⟨.label 0 [] (bP ++ jO) :: pf, of, oL', oBd', oVL', oB', bP', jO', bC', sB', flB',
              by simp [findLabel?, hNameFalse, hFL], ?_, by simp [hFr],
              hPSub, hBSub, hKP, hND, hDP, hBED, hJBD, hImg, hKds, hPS, hPN, hBF, hBFSub, hOuter, hIH⟩
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact ⟨_, rfl⟩
            · exact hLbl g hg'

/-- Helper: `ScopeKindsAligned` preserved across `Spec.bindParams`. -/
private theorem scopeKindsAligned_bindParams {localKinds : LocalKinds}
    {jcEnv env' : Spec.Env .bits32} {jcJoins : List (FVarId × Spec.Join .bits32)}
    {resTy : Option ImpureType} {ps : Array (LCNF.Param .impure)}
    {vs : Array (Spec.Value .bits32)}
    (prev : ScopeKindsAligned localKinds ⟨jcEnv, jcJoins, resTy⟩)
    (keptParams : ∀ p ∈ ps.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .erased ∧ t ≠ .void)
    (paramScal : ∀ p ∈ ps.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
      findLocalKind? localKinds p.fvarId = some (scalarKind s).abiKind)
    (paramNonU8 : ∀ p ∈ ps.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .scalar .uint8 →
      findLocalKind? localKinds p.fvarId ≠ some .uint8)
    (hBind : Spec.bindParams jcEnv ps vs = .ok env') :
    ScopeKindsAligned localKinds ⟨env', jcJoins, resTy⟩ := by
  obtain ⟨_, pairs, rfl, hInfo⟩ := bindParams_list_eq hBind
  obtain ⟨hEnvEq, hChecked⟩ := hInfo keptParams
  have go : ∀ (l : List (LCNF.Param .impure × Spec.Value .bits32))
      (acc : Spec.Env .bits32),
      ScopeKindsAligned localKinds ⟨acc, jcJoins, resTy⟩ →
      (∀ q ∈ l, ∃ t, ImpureType.ofExpr? q.1.type = some t ∧
        Spec.checkedValue q.2 t = .ok q.2 ∧
        (∀ s, ImpureType.ofExpr? q.1.type = some (.scalar s) →
          findLocalKind? localKinds q.1.fvarId = some (scalarKind s).abiKind) ∧
        (∀ t', ImpureType.ofExpr? q.1.type = some t' → t' ≠ .scalar .uint8 →
          findLocalKind? localKinds q.1.fvarId ≠ some .uint8)) →
      ScopeKindsAligned localKinds ⟨l.map (fun q => (q.1.fvarId, q.2)) ++ acc, jcJoins, resTy⟩ := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons q qs ih =>
        intro acc hAcc hAll
        have hTail := ih acc hAcc (fun r hr => hAll r (List.mem_cons_of_mem _ hr))
        obtain ⟨t, hTy, hChk, hS, hN⟩ := hAll q (List.mem_cons_self ..)
        let dFake : LCNF.LetDecl .impure := ⟨q.1.fvarId, q.1.binderName, q.1.type, .erased⟩
        exact scopeKindsAligned_boundScope (d := dFake) hTail hTy hChk hS hN
  rw [hEnvEq]
  apply go (ps.toList.zip vs.toList).reverse jcEnv prev
  intro q hq
  have hQMem := List.mem_reverse.mp hq
  obtain ⟨t, hTy, hChk⟩ := hChecked q hQMem
  have hPMem := (List.of_mem_zip hQMem).1
  exact ⟨t, hTy, hChk, paramScal q.1 hPMem, paramNonU8 q.1 hPMem⟩

/-- Helper: simple instructions emitted by `compileLetValue`, `compileArg`, etc. -/
private theorem compileArg_all_simple {ctx : Fir.Wasm.Context} {arg : Spec.Arg}
    {code : List Fir.Wasm.Instruction} {k : AbiKind}
    (ok : compileArg ctx arg = .ok (code, k)) :
    ∀ i ∈ code, i.hasSimpleFallthrough := by
  cases arg with
  | type _ h => nomatch h
  | erased =>
      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      intro i hi; simp at hi; subst i; trivial
  | fvar y =>
      simp only [compileArg] at ok
      cases hF : findLocalKind? ctx.localKinds y with
      | none => simp [hF] at ok
      | some fk =>
          simp only [hF, Except.ok.injEq, Prod.mk.injEq] at ok
          obtain ⟨rfl, rfl⟩ := ok
          intro i hi; simp at hi; subst i; trivial

/-- Execute a 4-instruction scalar `UInt8` constructor tag test (`localGet`, `const`, `eq`, `iff`)
with arbitrary enclosing frames. -/
theorem scalarUInt8_test_exec_frames
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {store : Wasm.Store Host} {locals : Wasm.Locals}
    {discrIndex : Nat} {actualTag expectedTag : UInt32}
    {thenBody elseBody rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (found : locals.get discrIndex = some (.i32 actualTag)) :
    atTime (returnMachine cache trap target.wasmModule hosts.env)
      ⟨store, .running locals
        ([.localGet discrIndex, .const expectedTag, .eq,
          .iff 0 0 thenBody elseBody] ++ rest), frames⟩ 4 =
    .inr ⟨store, .running locals
      (if actualTag = expectedTag then thenBody else elseBody),
      .label 0 locals.values rest :: frames⟩ := by
  let machine := returnMachine cache trap target.wasmModule hosts.env
  have s0 : machine 0
      ⟨store, .running locals
        ([.localGet discrIndex, .const expectedTag, .eq,
          .iff 0 0 thenBody elseBody] ++ rest), frames⟩ =
      .inr ⟨store, .running { locals with values := .i32 actualTag :: locals.values }
        (.const expectedTag :: .eq :: .iff 0 0 thenBody elseBody :: rest), frames⟩ := by
    simp only [machine, returnMachine, List.cons_append, List.nil_append, targetStepWithTerminal,
      hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def, found]
  have s1 : machine 1
      ⟨store, .running { locals with values := .i32 actualTag :: locals.values }
        (.const expectedTag :: .eq :: .iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running { locals with values := .i32 expectedTag :: .i32 actualTag :: locals.values }
        (.eq :: .iff 0 0 thenBody elseBody :: rest), frames⟩ := by
    simp [machine, returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def]
  have s2 : machine 2
      ⟨store, .running { locals with values := .i32 expectedTag :: .i32 actualTag :: locals.values }
        (.eq :: .iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running { locals with values := .i32 (if actualTag = expectedTag then 1 else 0) :: locals.values }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩ := by
    simp [machine, returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def]
  have s3 : machine 3
      ⟨store, .running { locals with values := .i32 (if actualTag = expectedTag then 1 else 0) :: locals.values }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running locals
        (if actualTag = expectedTag then thenBody else elseBody),
        .label 0 locals.values rest :: frames⟩ := by
    by_cases hEq : actualTag = expectedTag <;>
      simp [machine, returnMachine, targetStepWithTerminal, hEq]
  change atTime machine _ 4 = _
  rw [atTime_succ, atTime_succ, atTime_succ, atTime_succ, atTime_zero]
  simp only [s0, s1, s2, s3]

private theorem checkInstructions_ifElse_inv
    {vctx : Fir.Wasm.CheckContext} {s : Fir.Wasm.OperandStack}
    {pre thenBody elseBody : List Fir.Wasm.Instruction} {flow : Fir.Wasm.Flow}
    (allSimple : ∀ i ∈ pre, i.hasSimpleFallthrough)
    (ok : Fir.Wasm.checkInstructions vctx (some s) (pre ++ [.ifElse thenBody elseBody]) = .ok flow) :
    ∃ sIn thenFlow elseFlow,
      Fir.Wasm.checkInstructions vctx (some sIn) thenBody = .ok thenFlow ∧
      Fir.Wasm.checkInstructions vctx (some sIn) elseBody = .ok elseFlow ∧
      flow.branches = thenFlow.branches ++ elseFlow.branches := by
  obtain ⟨fPre, fIf, hPre, hIf, _, hBrEq⟩ := checkInstructions_append_ok ok
  have ⟨hSome, hBrPre⟩ := checkInstructions_fallthrough_some_of_all_simple allSimple hPre
  cases hFt : fPre.fallthrough with
  | none => simp [hFt] at hSome
  | some s' =>
      rw [hFt] at hIf
      rw [Fir.Wasm.checkInstructions_cons] at hIf
      cases hOne : Fir.Wasm.checkInstruction vctx (some s') (.ifElse thenBody elseBody) with
      | error _ => simp [hOne, bind, Except.bind] at hIf
      | ok fOne =>
          simp only [hOne, bind, Except.bind, Fir.Wasm.checkInstructions, pure, Except.pure,
            Except.ok.injEq] at hIf
          subst fIf
          unfold Fir.Wasm.checkInstruction at hOne
          obtain ⟨brIn, hPop, hOne⟩ := Concrete.validator_bind_ok hOne
          have hBrSome : ∃ sIn, brIn = some sIn := by
            simp only [Option.mapM, Option.bind] at hPop
            cases hP : Fir.Wasm.popKinds vctx.function.name s' [.uint32] with
            | error _ => simp [hP] at hPop
            | ok sIn => simp only [hP, Functor.map, Except.map, Except.ok.injEq] at hPop; exact ⟨sIn, hPop.symm⟩
          obtain ⟨sIn, rfl⟩ := hBrSome
          obtain ⟨thenFlow, hThen, hOne⟩ := Concrete.validator_bind_ok hOne
          obtain ⟨elseFlow, hElse, hOne⟩ := Concrete.validator_bind_ok hOne
          obtain ⟨ft, _, hOne⟩ := Concrete.validator_bind_ok hOne
          have hEqOne : fOne = { fallthrough := ft, branches := thenFlow.branches ++ elseFlow.branches } := by
            cases ft with
            | none =>
                simp only [pure, Except.pure, Except.ok.injEq] at hOne
                exact hOne.symm
            | some actual =>
                dsimp only at hOne
                split at hOne
                · simp only [pure, Except.pure, Except.ok.injEq] at hOne
                  exact hOne.symm
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOne
          subst hEqOne
          exact ⟨sIn, thenFlow, elseFlow, hThen, hElse, by simp [hBrEq, hBrPre]⟩

private theorem compileJump_prefix_simple
    {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array Spec.Arg}
    {code : List Fir.Wasm.Instruction}
    (ok : compileJump ctx j args = .ok code) :
    ∃ pre, code = pre ++ [.br j] ∧ ∀ i ∈ pre, i.hasSimpleFallthrough := by
  unfold compileJump at ok
  cases hJ : findJoinPoint? ctx.joins j with
  | none => simp [hJ, throw, throwThe, MonadExceptOf.throw] at ok
  | some jd =>
      simp only [hJ] at ok
      by_cases hArity : (args.size != jd.params.size) = true
      · simp [hArity, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
      · simp only [hArity, Bool.false_eq_true, ↓reduceIte] at ok
        rw [← Array.foldlM_toList] at ok
        have hFold : ∀ (pairs : List (LCNF.Param .impure × Spec.Arg)) acc res,
            (∀ i ∈ acc, i.hasSimpleFallthrough) →
            pairs.foldlM (fun instructions pair => do
              let expected ← checkedJoinParamKind jd pair.fst
              let (argument, actual) ←
                match pair.snd, expected with
                | .erased, .object => pure ([Instruction.i32Const .object 0], AbiKind.object)
                | arg@(.fvar fvarId), .object =>
                    let compiled@(_, actual) ← compileArg ctx arg
                    if actual == AbiKind.tobject && guardedObjectJoinParam jd pair.fst then
                      pure ([Instruction.localGetObject fvarId], AbiKind.object)
                    else
                      pure compiled
                | arg, _ => compileArg ctx arg
              unless actual.leanCompatible expected do
                throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
              return instructions ++ argument) acc = .ok res →
            ∀ i ∈ res, i.hasSimpleFallthrough := by
          intro pairs
          induction pairs with
          | nil => intro acc res hA hO; cases hO; exact hA
          | cons pair ps ih =>
              intro acc res hA hO
              rw [List.foldlM_cons] at hO
              obtain ⟨mid, hMid, hRest⟩ := Concrete.validator_bind_ok hO
              have hMidSimple : ∀ i ∈ mid, i.hasSimpleFallthrough := by
                rcases pair with ⟨p, a⟩
                obtain ⟨expected, _, hMid⟩ := Concrete.validator_bind_ok hMid
                have hFinish : ∀ (argCode : List Instruction) (actual : AbiKind),
                    (∀ i ∈ argCode, i.hasSimpleFallthrough) →
                    (if actual.leanCompatible expected = true then
                        (pure (acc ++ argCode) : Except CompileError (List Instruction))
                      else do
                        let _ ← (throw (CompileError.malformed
                          "jump argument is not Lean-compatible with its join parameter ABI") :
                          Except CompileError PUnit)
                        pure (acc ++ argCode)) = .ok mid →
                    ∀ i ∈ mid, i.hasSimpleFallthrough := by
                  intro argCode actual hAC hIf
                  split at hIf
                  · simp only [pure, Except.pure, Except.ok.injEq] at hIf
                    subst mid
                    intro i hi
                    rcases List.mem_append.mp hi with h1 | h2
                    · exact hA i h1
                    · exact hAC i h2
                  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hIf
                dsimp only at hMid
                cases a with
                | type _ h => nomatch h
                | erased =>
                    cases expected with
                    | object =>
                        exact hFinish [.i32Const .object 0] .object
                          (fun i hi => by simp at hi; subst i; trivial) hMid
                    | _ =>
                        obtain ⟨⟨argCode, actual⟩, hArg, hDone⟩ := Concrete.validator_bind_ok hMid
                        exact hFinish argCode actual (compileArg_all_simple hArg) hDone
                | fvar y =>
                    cases expected with
                    | object =>
                        obtain ⟨⟨c0, act0⟩, hArg, hBr⟩ := Concrete.validator_bind_ok hMid
                        split at hBr
                        · exact hFinish [.localGetObject y] .object
                            (fun i hi => by simp at hi; subst i; trivial) hBr
                        · exact hFinish c0 act0 (compileArg_all_simple hArg) hBr
                    | _ =>
                        obtain ⟨⟨argCode, actual⟩, hArg, hDone⟩ := Concrete.validator_bind_ok hMid
                        exact hFinish argCode actual (compileArg_all_simple hArg) hDone
              exact ih mid res hMidSimple hRest
        obtain ⟨argInstrs, hArgFold, hPure⟩ := Concrete.validator_bind_ok ok
        simp only [pure, Except.pure, Except.ok.injEq] at hPure
        refine ⟨argInstrs ++ jd.params.toList.reverse.map (fun p => Instruction.localSet p.fvarId),
          hPure.symm, ?_⟩
        intro i hi
        rcases List.mem_append.mp hi with h1 | h2
        · exact hFold _ [] argInstrs (by simp) hArgFold i h1
        · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2; trivial

/- Execute any `ResetReuseBody` (and mutually `ResetReuseAlts`) on the concrete
hosted machine from any matched state with an arbitrary enclosing `FrameStack`,
by plain `Nat` induction on `sizeOf` (zero well-founded recursion overhead). -/
private theorem run_or_exhaust_aux
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32}
    {src : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {initial : StructuredWasmState Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {vctx : Fir.Wasm.CheckContext}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (safe : NoLocalFault mod entry oracle input)
    (vctxKinds : ∀ x, vctx.localKind? x = findLocalKind? (fn.params.toList ++ fn.locals.toList) x)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (sz : Nat) :
    (∀ {body : Spec.Code} {b n time : Nat}
      {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
      {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
      {labels : LabelContext} {program outer : Wasm.Program}
      {frames : List StructuredWasmFrame} {store : Wasm.Store Host}
      {ls : Wasm.Locals} {am : AddrMap}
      {vLabels : List Fir.Wasm.LabelTarget}
      {sValid : Fir.Wasm.OperandStack} {flValid : Fir.Wasm.Flow}
      (_chain : ResetReuseBody body b), sizeOf body ≤ sz →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩ →
      rt.trace = input.rt.trace → rt.world = input.rt.world → rt.globals = input.rt.globals →
      KeepsResult sc →
      ctx.localKinds = fn.params.toList ++ fn.locals.toList →
      BodyScalarKindsAligned (fn.params.toList ++ fn.locals.toList) body →
      BodyNonUInt8Aligned (fn.params.toList ++ fn.locals.toList) body →
      ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders body) →
      EnvDisjoint sc.env (ImpureHygiene.codeBinders body) →
      BodyDefaultLast body →
      JoinsDisjoint sc.joins (ImpureHygiene.codeBinders body) →
      (∀ j jc, sc.joins.lookup j = some jc → findJoinPoint? ctx.joins j = some jc.decl) →
      compileCode ctx body = .ok code →
      instructions src fn labels code = .ok program →
      LocalImage am sc (fun _ => True) fn ls →
      ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) sc →
      ls.values = [] →
      HeapRel tables rt.heap store.host.runtime.heap am →
      store.host.closureDescriptors = tables.descriptors →
      clearFailure store = store →
      FrameStack tables mod entry input oracle cache trap src target hosts fn
        initial sc.result vctx labels sc.joins frames ls am
        (ImpureHygiene.codeBinders body) vLabels flValid.branches →
      Fir.Wasm.checkInstructions { vctx with labels := vLabels } (some sValid) code = .ok flValid →
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
        .inr ⟨store, .running ls (program ++ outer), frames⟩ →
      RunOutcome tables mod entry input oracle cache trap target hosts initial rt store am) ∧
    (∀ {alts : List (LCNF.Alt .impure)} {b n time : Nat}
      {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
      {ctx : Fir.Wasm.Context} {discr : FVarId} {discrVal : Spec.Value .bits32} {tag : Nat}
      {alt : LCNF.Alt .impure} {fallback code : List Fir.Wasm.Instruction}
      {labels : LabelContext} {program outer : Wasm.Program}
      {frames : List StructuredWasmFrame} {store : Wasm.Store Host}
      {ls : Wasm.Locals} {am : AddrMap}
      {vLabels : List Fir.Wasm.LabelTarget}
      {sValid : Fir.Wasm.OperandStack} {flValid : Fir.Wasm.Flow}
      (_altsOk : ResetReuseAlts alts b), sizeOf alts ≤ sz →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc alt.getCode, [], rt⟩ →
      rt.trace = input.rt.trace → rt.world = input.rt.world → rt.globals = input.rt.globals →
      KeepsResult sc →
      ctx.localKinds = fn.params.toList ++ fn.locals.toList →
      AltsScalarKindsAligned (fn.params.toList ++ fn.locals.toList) alts →
      AltsNonUInt8Aligned (fn.params.toList ++ fn.locals.toList) alts →
      ImpureHygiene.BinderNamesUnique (ImpureHygiene.altsBinders alts) →
      EnvDisjoint sc.env (ImpureHygiene.altsBinders alts) →
      AltsDefaultLast alts →
      JoinsDisjoint sc.joins (ImpureHygiene.altsBinders alts) →
      (∀ j jc, sc.joins.lookup j = some jc → findJoinPoint? ctx.joins j = some jc.decl) →
      sc.get discr = .ok discrVal →
      Spec.discriminator rt.heap discrVal = .ok tag →
      alts.find? (fun
          | .ctorAlt i _ => i.cidx == tag
          | .default _ => true) = some alt →
      compileCaseFallback ctx alts = .ok fallback →
      compileCaseChain ctx discr alts fallback = .ok code →
      CaseChainAdapted ctx src fn labels discr alts fallback program →
      LocalImage am sc (fun _ => True) fn ls →
      ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) sc →
      ls.values = [] →
      HeapRel tables rt.heap store.host.runtime.heap am →
      store.host.closureDescriptors = tables.descriptors →
      clearFailure store = store →
      FrameStack tables mod entry input oracle cache trap src target hosts fn
        initial sc.result vctx labels sc.joins frames ls am
        (ImpureHygiene.altsBinders alts) vLabels flValid.branches →
      Fir.Wasm.checkInstructions { vctx with labels := vLabels } (some sValid) code = .ok flValid →
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
        .inr ⟨store, .running ls (program ++ outer), frames⟩ →
      RunOutcome tables mod entry input oracle cache trap target hosts initial rt store am) := by
  induction sz with
  | zero =>
      constructor
      · intro body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSz
        have hPos : 0 < sizeOf body := by cases body <;> (simp_wf; try omega)
        omega
      · intro alts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSz
        have hPos : 0 < sizeOf alts := by cases alts <;> (simp_wf; try omega)
        omega
  | succ sz ih =>
      constructor
      · intro body b n time sc rt ctx code labels program outer frames store ls am vLabels sValid flValid
          chain hSz sourceAt traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8 uniqueBinders
          envDisj bodyDefLast joinsDisj joinsAgree compiled emitted image scKinds empty heap descriptors
          ready fstack hValid targetAt
        { cases chain with
  | done x =>
      left
      obtain ⟨next, step⟩ := return_progress safe traceEq sourceAt
      obtain ⟨v, get, stateEq⟩ := return_source rfl kept step
      obtain ⟨c, localVal, valRel⟩ := image.reads trivial get
      obtain ⟨i, slot, read⟩ := image.physical localVal
      rw [return_compiled compiled] at emitted
      rw [return_adapted emitted slot] at targetAt
      have terminal := execute_return_frames targetAt read empty fstack.labelsOnly
      have finalSource : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) = .inr ⟨.ret v, [], rt⟩ := by
        simp only [Spec.atTime, sourceAt, step, stateEq]
      exact ⟨n + 1, time + frames.length + 4, rt, v, c, am, store, finalSource, traceEq, worldEq,
        globalsEq, persistentPreserved_refl _, .refl _, heap, valRel, rfl, rfl, terminal⟩
  | @literal d lit tail b' rhs scalar rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders, ImpureHygiene.BinderNamesUnique, List.pairwise_cons] at uniqueBinders
      simp only [ImpureHygiene.codeBinders] at envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := literal_progress_rt safe traceEq sourceAt rhs scalar
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨kind, v, rfl, _, valueEq, stepEq⟩ := step_literal rhs rfl step head
      obtain ⟨idx, inst, c, heapEq, val, found, rfl, push⟩ := scalar_shape am scalar valueEq part
      rw [heapEq] at stepEq
      have valid := findFVar?_lt_length found
      rw [show (fn.params.toList ++ fn.locals.toList).length = ls.params.length + ls.locals.length
        by simpa using image.shape] at valid
      let pushed := { ls with values := physicalOfLane c.toLaneValue :: ls.values }
      obtain ⟨out, setOk⟩ := locals_set?_exists (locals := pushed)
        (value := physicalOfLane c.toLaneValue) valid
      have pushStep : ∀ k, returnMachine cache trap target.wasmModule hosts.env k
          ⟨store, .running ls (inst :: .localSet idx :: (last ++ outer)), frames⟩ =
          .inr ⟨store, .running pushed (.localSet idx :: (last ++ outer)), frames⟩ := by
        have hP := Push.step hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
          (classifyHeapTrap (viewEvents id) trap) (initial := store) push
          (fun _ => rfl) (fun _ => rfl) target.wasmModule hosts.env ls
          (.localSet idx :: (last ++ outer)) frames
        exact hP.2
      have setExec : Wasm.execOne 1 target.wasmModule store pushed (.localSet idx) hosts.env =
          .Fallthrough store { out with values := ls.values } := by
        simp only [Wasm.execOne.eq_def, pushed, setOk]
      have later : atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 2) =
          .inr ⟨store, .running { out with values := ls.values } (last ++ outer), frames⟩ := by
        rw [List.append_assoc] at targetAt
        rw [atTime_succ, atTime_succ, targetAt]
        dsimp only
        simp only [List.cons_append, List.nil_append]
        rw [pushStep time]
        dsimp only
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, setExec]
      have lengths := locals_lengths_of_set? setOk
      have changed := localUpdate_of_set? setOk
      let out' : Wasm.Locals := { out with values := ls.values }
      have imgOut : LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out' := by
        let img' := image.assign found (.refl _) val changed lengths.1 lengths.2
        exact {
          locals := img'.locals
          shape := img'.shape
          reads := fun _ get => img'.reads (.inr trivial) get
          physical := fun h => img'.physical h
        }
      have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, [], rt⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr stepEq
      -- Extract `ImpureType.ofExpr? d.type` and `checkedValue` from `step` for `ScopeKindsAligned`
      have hEval := evalLet_of_step rfl step
      unfold Spec.evalLet at hEval
      obtain ⟨tD, hNeedT, hEval⟩ := Spec.bind_ok hEval
      have hTyD : ImpureType.ofExpr? d.type = some tD := by
        unfold Spec.need at hNeedT; split at hNeedT <;> cases hNeedT; assumption
      rw [rhs] at hEval
      obtain ⟨⟨h1, v1⟩, hLit1, hCont⟩ := Spec.bind_ok hEval
      unfold Spec.continueLet at hCont
      obtain ⟨v2, hChk, hEq2⟩ := Spec.bind_ok hCont
      cases hEq2
      have hV2 : v2 = v := by
        have hEqS : Spec.boundScope sc d.fvarId v2 = Spec.boundScope sc d.fvarId v := by
          cases stepEq; rfl
        injection hEqS with hEnv
        injection hEnv with hHead
        exact congrArg Prod.snd hHead
      subst v2
      have scKinds' := scopeKindsAligned_boundScope scKinds hTyD hChk bodyScal.1 bodyNonU8.1
      have envDisj' : EnvDisjoint (Spec.boundScope sc d.fvarId v).env (ImpureHygiene.codeBinders tail) := by
        intro y hy b hb
        simp only [Spec.boundScope, List.lookup] at hy
        cases hY : (y == d.fvarId) with
        | true =>
            have hEqY := fvar_eq_of_beq hY; subst hEqY
            exact uniqueBinders.1 b hb
        | false =>
            simp only [hY] at hy
            exact envDisj y hy b (List.mem_cons_of_mem _ hb)
      have changed' : LocalUpdate ls out' idx (physicalOfLane c.toLaneValue) := changed
      have fstack' := fstack.updateLocal (.refl _) found (List.mem_cons_self ..)
        (fun y hy => List.mem_cons_of_mem _ hy) changed' lengths.1 lengths.2
      have hSimple : ∀ i ∈ compileLiteral kind lit ++ [.localSet d.fvarId], i.hasSimpleFallthrough := by
        cases lit with
        | nat k => exact False.elim (scalar ⟨_, .nat k⟩)
        | str s => exact False.elim (scalar ⟨_, .str s⟩)
        | _ => intro i hi; simp [compileLiteral] at hi; rcases hi with rfl | rfl <;> trivial
      obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
      have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple hSimple h1
      cases hFt : f1.fallthrough with
      | none => simp [hFt] at hSome
      | some s' =>
          rw [hFt] at h2
          rw [hBr1, List.nil_append] at hBrEq
          exact ih.1 rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz)) reachedNext
            traceEq worldEq globalsEq kept localKindsEq bodyScal.2 bodyNonU8.2 uniqueBinders.2
            envDisj' bodyDefLast (fun k hk b hb => joinsDisj k hk b (List.mem_cons_of_mem _ hb)) joinsAgree
            compiledRest emittedRest imgOut scKinds' empty heap descriptors ready
            (hBrEq ▸ fstack') h2 later
  | @enumCtor d info tail b' rhs tag bound keptDecl rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders, ImpureHygiene.BinderNamesUnique, List.pairwise_cons] at uniqueBinders
      simp only [ImpureHygiene.codeBinders] at envDisj joinsDisj fstack
      have reachedNext := enum_source_rt rhs tag bound keptDecl safe traceEq sourceAt
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨k, rfl⟩ := enum_compiled rhs head
      have invoke := enum_call tag bound store k
      rw [ready] at invoke
      obtain ⟨idx, out, found, write, pars, locals, stack, _, run⟩ := call_set (args := [])
        hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
        (classifyHeapTrap (viewEvents id) trap) adapted resolved part
        (hf := allocCtorFn info #[] k) rfl rfl rfl invoke ls image.shape (fun _ => rfl)
        (last ++ outer) frames
      rw [List.append_assoc] at targetAt
      have later := run initial time targetAt
      let img' := image.assign found (.refl _) (.tagged info.cidx bound) write pars locals
      have hStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc (.let d tail), [], rt⟩ =
          .inr ⟨.code (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))) tail, [], rt⟩ := by
        rw [Spec.atTime, sourceAt] at reachedNext; exact reachedNext
      have hEval := evalLet_of_step rfl hStep
      unfold Spec.evalLet at hEval
      obtain ⟨tD, hNeedT, hEval⟩ := Spec.bind_ok hEval
      have hTyD : ImpureType.ofExpr? d.type = some tD := by
        unfold Spec.need at hNeedT; split at hNeedT <;> cases hNeedT; assumption
      rw [rhs] at hEval
      obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
      simp only [tag, Bool.false_eq_true, ↓reduceIte] at hEval
      obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
      obtain ⟨⟨_, v1⟩, _, hCont⟩ := Spec.bind_ok hEval
      unfold Spec.continueLet at hCont
      obtain ⟨v2, hChk, hEq2⟩ := Spec.bind_ok hCont
      have hV2 : v2 = .object (.tagged info.cidx bound) := by
        have hStEq : ({ control := .code (Spec.boundScope sc d.fvarId v2) tail, rt := _ } : Spec.State .bits32) =
            { control := .code (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))) tail, rt := rt } :=
          Except.ok.inj hEq2
        have hC := congrArg Spec.State.control hStEq
        injection hC with hSc _
        injection hSc with hEnv
        injection hEnv with hHead
        exact congrArg Prod.snd hHead
      subst v2
      have scKinds' := scopeKindsAligned_boundScope scKinds hTyD hChk bodyScal.1 bodyNonU8.1
      have envDisj' : EnvDisjoint (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))).env
          (ImpureHygiene.codeBinders tail) := by
        intro y hy b hb
        simp only [Spec.boundScope, List.lookup] at hy
        cases hY : (y == d.fvarId) with
        | true =>
            have hEqY := fvar_eq_of_beq hY; subst hEqY
            exact uniqueBinders.1 b hb
        | false =>
            simp only [hY] at hy
            exact envDisj y hy b (List.mem_cons_of_mem _ hb)
      have fstack' := fstack.updateLocal (.refl _) found (List.mem_cons_self ..)
        (fun y hy => List.mem_cons_of_mem _ hy) write pars locals
      obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
      have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
        (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> trivial) h1
      cases hFt : f1.fallthrough with
      | none => simp [hFt] at hSome
      | some s' =>
          rw [hFt] at h2
          rw [hBr1, List.nil_append] at hBrEq
          exact ih.1 rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz)) reachedNext
            traceEq worldEq globalsEq kept localKindsEq bodyScal.2 bodyNonU8.2 uniqueBinders.2
            envDisj' bodyDefLast (fun k hk b hb => joinsDisj k hk b (List.mem_cons_of_mem _ hb)) joinsAgree
            compiledRest emittedRest { img' with reads := fun _ get => img'.reads (.inr trivial) get }
            scKinds' (stack.trans empty) heap descriptors ready (hBrEq ▸ fstack') h2 later
  | @refCtor d info raw tail b' rhs ref rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders, ImpureHygiene.BinderNamesUnique, List.pairwise_cons] at uniqueBinders
      simp only [ImpureHygiene.codeBinders] at envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := refCtor_progress safe traceEq sourceAt rhs
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      rw [List.append_assoc] at targetAt
      rcases refCtor_step_exec_frames accepted admissible entryArgs owned sourceAt rhs ref step
        head part image adapted resolved heap targetAt with
        ⟨v, out, mem, am', idx, nextEq, persStep, ext, postHeap, keepCharge,
          found, ⟨cv, _, write⟩, pars, locals, ⟨img'⟩, stack, later⟩ |
        ⟨failAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
      · have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) =
            .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, [], { rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
        have hEval := evalLet_of_step rfl step
        unfold Spec.evalLet at hEval
        obtain ⟨tD, hNeedT, hEval⟩ := Spec.bind_ok hEval
        have hTyD : ImpureType.ofExpr? d.type = some tD := by
          unfold Spec.need at hNeedT; split at hNeedT <;> cases hNeedT; assumption
        rw [rhs] at hEval
        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
        simp only [ref, ↓reduceIte] at hEval
        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
        obtain ⟨⟨_, v1⟩, _, hCont⟩ := Spec.bind_ok hEval
        unfold Spec.continueLet at hCont
        obtain ⟨v2, hChk, hEq2⟩ := Spec.bind_ok hCont
        cases hEq2
        have hV2 : v2 = v := by
          have hEqS : Spec.boundScope sc d.fvarId v2 = Spec.boundScope sc d.fvarId v := by
            cases nextEq; rfl
          injection hEqS with hEnv; injection hEnv with hHead; exact congrArg Prod.snd hHead
        subst v2
        have scKinds' := scopeKindsAligned_boundScope scKinds hTyD hChk bodyScal.1 bodyNonU8.1
        have envDisj' : EnvDisjoint (Spec.boundScope sc d.fvarId v).env (ImpureHygiene.codeBinders tail) := by
          intro y hy b hb
          simp only [Spec.boundScope, List.lookup] at hy
          cases hY : (y == d.fvarId) with
          | true =>
              have hEqY := fvar_eq_of_beq hY; subst hEqY
              exact uniqueBinders.1 b hb
          | false =>
              simp only [hY] at hy
              exact envDisj y hy b (List.mem_cons_of_mem _ hb)
        have fstack' := fstack.updateLocal ext found (List.mem_cons_self ..)
          (fun y hy => List.mem_cons_of_mem _ hy) write pars locals
        have hSimple : ∀ i ∈ valueCode ++ [.localSet d.fvarId], i.hasSimpleFallthrough := by
          obtain ⟨kinds, result, hVC, _⟩ := compiled_constructor rhs head
          rw [hVC]
          intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · rw [Array.toList_map] at h1a
              obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1a
              cases a with
              | erased | fvar _ => trivial
              | type _ h => nomatch h
            · simp at h1b; subst i; trivial
          · simp at h2; subst i; trivial
        obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
        have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple hSimple h1
        cases hFt : f1.fallthrough with
        | none => simp [hFt] at hSome
        | some s' =>
            rw [hFt] at h2
            rw [hBr1, List.nil_append] at hBrEq
            exact RunOutcome.prepend (store' := replaceHeap store mem) persStep ext rfl rfl keepCharge <|
              ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal.2 bodyNonU8.2
                uniqueBinders.2 envDisj' bodyDefLast (fun k hk b hb => joinsDisj k hk b (List.mem_cons_of_mem _ hb))
                joinsAgree compiledRest emittedRest img' scKinds' (stack.trans empty)
                postHeap descriptors rfl (hBrEq ▸ fstack') h2 later
      · right
        refine ⟨failAt, witness, cut, ?_, idxEq, classified, live, stopped⟩
        intro budget smallBound
        have nextReached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) = .inr next := by
          rw [Spec.atTime, sourceAt]; exact step
        have hSmall := smallBound (n + 1) next nextReached
        exact noRoom budget (Nat.le_trans (Nat.add_le_add_left hSmall heapBase)
          (by decide : heapBase + floorBytes ≤ wordModulus))
  | @read d tail b' kind rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders, ImpureHygiene.BinderNamesUnique, List.pairwise_cons] at uniqueBinders
      simp only [ImpureHygiene.codeBinders] at envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := read_progress_rt safe traceEq sourceAt kind
      obtain ⟨valueCode, restCode, head, compiledRest, rfl⟩ := compileCode_let_inv compiled
      obtain ⟨first, last, part, emittedRest, rfl⟩ := split_program emitted
      rw [List.append_assoc] at targetAt
      have imported : ImportedCallObservationLaw target.wasmModule hosts.env :=
        resolvedImportedCallObservationLaw adapted resolved
          (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
      have law := targetTraceStepLaw (terminal := readReturn cache)
        (classifyTrap := classifyHeapTrap (viewEvents id) trap) imported
      have seg : ∃ advance : SegmentAdvance
          (target := localMachine (readReturn cache) trap imported)
          (ReadAfter ⟨.code sc (.let d tail), [], rt⟩ sc d.fvarId tail am (fun _ => True) fn
            store ls (last ++ outer) frames)
          next time ⟨store, .running ls (first ++ (last ++ outer)), frames⟩,
          advance.segment.last = time + 3 := by
        cases kind with
        | object i x rhs keptD =>
            exact object_projection_segment (reuse := .frontier) rhs keptD rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) frames time
        | usize i x rhs =>
            exact usize_projection_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) frames time
        | scalar i off x rhs _ =>
            exact scalar_projection_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) frames time
        | unbox x rhs _ =>
            exact unbox_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) frames time
        | shared x rhs =>
            exact isShared_segment (reuse := .frontier) rhs rfl step head part trivial heap image
              adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law (last ++ outer) frames time
      obtain ⟨adv, len⟩ := seg
      have atEnd : atTime (returnMachine cache trap target.wasmModule hosts.env) initial
          adv.segment.last = .inr (adv.segment.states adv.segment.last) := by
        let interval := RankedAdvance.ofSegment (target := localMachine (readReturn cache) trap imported)
          (st := ⟨.code sc (.let d tail), [], rt⟩) (rank := codeRank) adv
        have go : ∀ k, time ≤ k → k ≤ interval.last →
            atTime (returnMachine cache trap target.wasmModule hosts.env) initial k =
              .inr (interval.states k) := by
          intro k le
          induction le with
          | refl => intro _; rw [interval.starts, targetAt]
          | @step j le ihK =>
              intro endIdx
              rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
              exact interval.follows j le endIdx
        exact go interval.last interval.mono (Nat.le_refl _)
      obtain ⟨v, out, nextEq, pcEq, framesEq, stack, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
      have rebuild : adv.segment.states adv.segment.last =
          ⟨store, .running out (last ++ outer), frames⟩ := by
        cases hS : adv.segment.states adv.segment.last with
        | mk s c f =>
            rw [hS] at pcEq framesEq storeEq
            dsimp only at pcEq framesEq storeEq
            subst c f
            rw [storeEq.trans ready]
      rw [rebuild, len] at atEnd
      -- Extract `out`'s local update on `d.fvarId` directly from `part` and `first`!
      obtain ⟨xRead, opRead, _, hVC⟩ := kind.lower head
      have hPart : instructions src fn labels [.localGet xRead, .call (.runtime opRead), .localSet d.fvarId] = .ok first := by
        simpa [hVC] using part
      simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at hPart
      cases hIdxX : findFVar? (fn.params.toList ++ fn.locals.toList) xRead with
      | none => simp [hIdxX, throw] at hPart
      | some idxX =>
          simp only [hIdxX] at hPart
          cases hCallId : callIndex? src (.runtime opRead) with
          | none => simp [hCallId, throw] at hPart
          | some callId =>
              simp only [hCallId] at hPart
              cases hIdxD : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId with
              | none => simp [hIdxD, throw] at hPart
              | some idxD =>
                  simp only [hIdxD, Except.ok.injEq] at hPart
                  subst first
                  -- Trace the 3 target steps one-by-one from `atEnd` to extract `LocalUpdate ls out idxD`!
                  have hUpdD : ∃ valD, LocalUpdate ls out idxD valD ∧
                      out.params.length = ls.params.length ∧ out.locals.length = ls.locals.length := by
                    have h3 := atEnd
                    rw [show time + 3 = (time + 2) + 1 by omega, atTime_succ] at h3
                    rw [show time + 2 = (time + 1) + 1 by omega, atTime_succ] at h3
                    rw [atTime_succ, targetAt] at h3
                    dsimp only at h3
                    simp only [List.cons_append, List.nil_append] at h3
                    cases h1 : returnMachine cache trap target.wasmModule hosts.env time
                        ⟨store, .running ls (.localGet idxX :: .call callId :: .localSet idxD :: (last ++ outer)), frames⟩ with
                    | inl _ => rw [h1] at h3; cases h3
                    | inr s1 =>
                        rw [h1] at h3; dsimp only at h3
                        cases h2 : returnMachine cache trap target.wasmModule hosts.env (time + 1) s1 with
                        | inl _ => rw [h2] at h3; cases h3
                        | inr s2 =>
                            rw [h2] at h3; dsimp only at h3
                            -- Invert step 0 (`h1`): `.localGet idxX`
                            have hS1 : ∃ vX, s1 = ⟨store, .running { ls with values := vX :: ls.values }
                                (.call callId :: .localSet idxD :: (last ++ outer)), frames⟩ := by
                              cases hGX : ls.get idxX with
                              | none =>
                                  simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                                    Wasm.execOne.eq_def, hGX] at h1
                                  cases h1
                              | some vX =>
                                  simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                                    Wasm.execOne.eq_def, hGX, Sum.inr.injEq] at h1
                                  exact ⟨vX, h1.symm⟩
                            obtain ⟨vX, rfl⟩ := hS1
                            -- Invert step 1 (`h2`): imported `.call callId` preserves `ls.params`/`ls.locals`
                            have hS2 : ∃ st' vals', s2 = ⟨st', .running { ls with values := vals' }
                                (.localSet idxD :: (last ++ outer)), frames⟩ := by
                              cases hImp : target.wasmModule.imports[callId]? with
                              | none =>
                                  exfalso
                                  obtain ⟨si, foundSi, _⟩ := runtimeImport_at_of_callIndex hCallId
                                  have hAt := adaptedImport_at adapted foundSi
                                  rw [hAt] at hImp; cases hImp
                              | some imp =>
                                  simp only [returnMachine, targetStepWithTerminal, hImp] at h2
                                  cases hExec : Wasm.execOne 1 target.wasmModule store
                                      { ls with values := vX :: ls.values } (.call callId) hosts.env with
                                  | Fallthrough nextStore nextLocals =>
                                      simp only [hExec, Sum.inr.injEq] at h2
                                      have hNL : ∃ vals', nextLocals = { ls with values := vals' } := by
                                        simp only [Wasm.execOne.eq_def] at hExec
                                        cases hRun : Wasm.run 0 target.wasmModule callId store (vX :: ls.values) hosts.env with
                                        | Success vs st' =>
                                            simp only [hRun, Wasm.Continuation.Fallthrough.injEq] at hExec
                                            exact ⟨vs, hExec.2.symm⟩
                                        | Trap _ _ | Invalid _ | OutOfFuel | Thrown _ _ _ =>
                                            simp [hRun] at hExec
                                      obtain ⟨vals', rfl⟩ := hNL
                                      exact ⟨nextStore, vals', h2.symm⟩
                                  | Trap _ _ => simp only [hExec] at h2; cases h2
                                  | _ => simp only [hExec] at h2; cases h2
                            obtain ⟨st', vals', rfl⟩ := hS2
                            -- Invert step 2 (`h3`): `.localSet idxD`
                            cases vals' with
                            | nil =>
                                simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                                  Wasm.execOne.eq_def] at h3
                                cases h3
                            | cons vD vsD =>
                                simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                                  Wasm.execOne.eq_def] at h3
                                cases hSet : Wasm.Locals.set?
                                    { params := ls.params, locals := ls.locals, values := vD :: vsD } idxD vD with
                                | none => simp only [hSet] at h3; cases h3
                                | some lsNew =>
                                    simp only [hSet, Sum.inr.injEq] at h3
                                    have hOutEq : ({ lsNew with values := vsD } : Wasm.Locals) = out := by
                                      cases h3; rfl
                                    subst out
                                    have hLens := locals_lengths_of_set? hSet
                                    have hUpd := localUpdate_of_set? hSet
                                    exact ⟨vD, hUpd, hLens.1, hLens.2⟩
                  obtain ⟨valD, writeD, parsD, locsD⟩ := hUpdD
                  have hEval := evalLet_of_step rfl step
                  unfold Spec.evalLet at hEval
                  obtain ⟨tD, hNeedT, hEval⟩ := Spec.bind_ok hEval
                  have hTyD : ImpureType.ofExpr? d.type = some tD := by
                    unfold Spec.need at hNeedT; split at hNeedT <;> cases hNeedT; assumption
                  have hChkD : ∃ v1, Spec.checkedValue v1 tD = .ok v := by
                    have hFinish : ∀ {h1 : Spec.Heap .bits32} {v1 : Spec.Value .bits32},
                        Spec.continueLet (Spec.State.mk (.code sc (.let d tail)) [] { rt with heap := h1 })
                          sc d.fvarId tD tail v1 = .ok next →
                        ∃ v1', Spec.checkedValue v1' tD = .ok v := by
                      intro h1 v1 hC
                      unfold Spec.continueLet at hC
                      obtain ⟨v2, hCh, hEq⟩ := Spec.bind_ok hC
                      have hStEq : Spec.State.mk (.code (Spec.boundScope sc d.fvarId v2) tail) []
                          { rt with heap := h1 } =
                          Spec.State.mk (.code (Spec.boundScope sc d.fvarId v) tail) [] rt :=
                        (Except.ok.inj hEq).trans nextEq
                      have hCtrlEq := congrArg Spec.State.control hStEq
                      injection hCtrlEq with hScEq _
                      injection hScEq with hEnvEq
                      injection hEnvEq with hHeadEq
                      have hV2 : v2 = v := congrArg Prod.snd hHeadEq
                      subst v2
                      exact ⟨v1, hCh⟩
                    cases kind with
                    | object _ _ rhs _ =>
                        rw [rhs] at hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨⟨_, v1⟩, _, hCont⟩ := Spec.bind_ok hEval
                        exact hFinish hCont
                    | usize _ _ rhs =>
                        rw [rhs] at hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨⟨_, v1⟩, _, hCont⟩ := Spec.bind_ok hEval
                        exact hFinish hCont
                    | scalar _ _ _ rhs _ =>
                        rw [rhs] at hEval
                        cases tD with
                        | scalar _ =>
                            obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                            obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                            obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                            obtain ⟨⟨_, v1⟩, _, hCont⟩ := Spec.bind_ok hEval
                            exact hFinish hCont
                        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hEval
                    | unbox _ rhs _ =>
                        rw [rhs] at hEval
                        cases tD with
                        | scalar _ =>
                            obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                            obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                            obtain ⟨⟨_, v1⟩, _, hCont⟩ := Spec.bind_ok hEval
                            exact hFinish hCont
                        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hEval
                    | shared _ rhs =>
                        rw [rhs] at hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨_, _, hEval⟩ := Spec.bind_ok hEval
                        obtain ⟨⟨_, v1⟩, _, hCont⟩ := Spec.bind_ok hEval
                        exact hFinish hCont
                  obtain ⟨v1, hChk⟩ := hChkD
                  have scKinds' := scopeKindsAligned_boundScope scKinds hTyD hChk bodyScal.1 bodyNonU8.1
                  have envDisj' : EnvDisjoint (Spec.boundScope sc d.fvarId v).env (ImpureHygiene.codeBinders tail) := by
                    intro y hy b hb
                    simp only [Spec.boundScope, List.lookup] at hy
                    cases hY : (y == d.fvarId) with
                    | true =>
                        have hEqY := fvar_eq_of_beq hY; subst hEqY
                        exact uniqueBinders.1 b hb
                    | false =>
                        simp only [hY] at hy
                        exact envDisj y hy b (by simp [ImpureHygiene.codeBinders, hb])
                  have fstack' := fstack.updateLocal (.refl _) hIdxD (List.mem_cons_self ..)
                    (fun y hy => List.mem_cons_of_mem _ hy) writeD parsD locsD
                  obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
                  have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
                    (fun i hi => by rw [hVC] at hi; simp at hi; rcases hi with rfl | rfl | rfl <;> trivial) h1
                  cases hFt : f1.fallthrough with
                  | none => simp [hFt] at hSome
                  | some s' =>
                      rw [hFt] at h2
                      rw [hBr1, List.nil_append] at hBrEq
                      have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                          (Spec.start mod entry input.args input.rt) (n + 1) =
                          .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, [], rt⟩ := by
                        rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
                      exact ih.1 rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz)) reachedNext
                        traceEq worldEq globalsEq kept localKindsEq bodyScal.2 bodyNonU8.2
                        uniqueBinders.2 envDisj' bodyDefLast
                        (fun k hk b hb => joinsDisj k hk b (List.mem_cons_of_mem _ hb)) joinsAgree
                        compiledRest emittedRest
                        { updated with reads := fun _ get => updated.reads (.inr trivial) get }
                        scKinds' (stack.trans empty) heap descriptors ready
                        (hBrEq ▸ fstack') h2 atEnd
  | @inc x amount check tail b' rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders] at uniqueBinders envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := inc_progress safe traceEq sourceAt
      obtain ⟨value, get, retained, nextEq⟩ := source_inc_step' rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap := persistentPreserved_retains retained
      have nonScalar := nonScalar_of_retains retained
      obtain ⟨restCode, compiledRest, rfl⟩ := compileCode_inc_nonPersistent_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cv, localVal, relVal⟩ := image.reads trivial get
      cases cv with
      | word32 a =>
          have objRel := relVal.toObjectRel nonScalar
          obtain ⟨idx, found, phys⟩ := image.physical localVal
          have loadX : ∀ i, findFVar? (fn.params.toList ++ fn.locals.toList) x = some i →
              ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
            intro i found'
            cases Option.some.inj (found'.symm.trans found)
            simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
          obtain ⟨mem, invoke, cursor, postHeap⟩ := incrementStep_of_objectRel heap objRel retained
          have done := exec_unary_void_call (op := .inc amount check) (hf := incrementFn amount check)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ outer) (frames := frames)
            adapted resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
          rw [List.append_assoc] at targetAt
          have later := atTime_add_of_returnMachine targetAt done
          have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
          have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
              WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
            intro wb; unfold WithinCharge at wb ⊢
            change mem.heapCursor ≤ _
            rw [cursor, heapBytes_retains retained]; exact wb
          obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
          have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
            (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> trivial) h1
          cases hFt : f1.fallthrough with
          | none => simp [hFt] at hSome
          | some s' =>
              rw [hFt] at h2
              rw [hBr1, List.nil_append] at hBrEq
              exact RunOutcome.prepend (rt' := { rt with heap := next.rt.heap }) (store' := replaceHeap store mem) persStep (.refl _) rfl rfl chargeKeep <|
                ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                  reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
                  uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiledRest emittedRest image
                  scKinds empty postHeap descriptors rfl
                  (hBrEq ▸ fstack) h2 later
      | word64 _ => cases relVal with | uint64 => exact False.elim (nonScalar _ rfl)
      | float32 _ => cases relVal with | float32 => exact False.elim (nonScalar _ rfl)
      | float64 _ => cases relVal with | float => exact False.elim (nonScalar _ rfl)
  | @dec x amount check known tail b' rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders] at uniqueBinders envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := dec_progress safe traceEq sourceAt
      obtain ⟨rfl, value, get, released, nextEq⟩ := source_dec_step rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap := persistentPreserved_release released
      have nonScalar := nonScalar_of_release released
      obtain ⟨restCode, compiledRest, rfl⟩ := compileCode_dec_nonPersistent_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cv, localVal, relVal⟩ := image.reads trivial get
      cases cv with
      | word32 a =>
          have objRel := relVal.toObjectRel nonScalar
          obtain ⟨idx, found, phys⟩ := image.physical localVal
          have loadX : ∀ i, findFVar? (fn.params.toList ++ fn.locals.toList) x = some i →
              ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
            intro i found'
            cases Option.some.inj (found'.symm.trans found)
            simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
          obtain ⟨mem, invoke, cursor, postHeap⟩ :=
            decrementStep_of_objectRel heap descriptors objRel released
          have done := exec_unary_void_call (op := .dec 1 check known)
            (hf := decrementFn 1 check known)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ outer) (frames := frames)
            adapted resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
          rw [List.append_assoc] at targetAt
          have later := atTime_add_of_returnMachine targetAt done
          have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextEq
          have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
              WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
            intro wb; unfold WithinCharge at wb ⊢
            change mem.heapCursor ≤ _
            rw [cursor, heapBytes_release released]; exact wb
          obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
          have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
            (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> trivial) h1
          cases hFt : f1.fallthrough with
          | none => simp [hFt] at hSome
          | some s' =>
              rw [hFt] at h2
              rw [hBr1, List.nil_append] at hBrEq
              exact RunOutcome.prepend (rt' := { rt with heap := next.rt.heap }) (store' := replaceHeap store mem) persStep (.refl _) rfl rfl chargeKeep <|
                ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                  reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
                  uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiledRest emittedRest image
                  scKinds empty postHeap descriptors rfl
                  (hBrEq ▸ fstack) h2 later
      | word64 _ => cases relVal with | uint64 => exact False.elim (nonScalar _ rfl)
      | float32 _ => cases relVal with | float32 => exact False.elim (nonScalar _ rfl)
      | float64 _ => cases relVal with | float => exact False.elim (nonScalar _ rfl)
  | @persistent body' tail b' skip rest =>
      rw [Elided.lower skip] at compiled
      have hBS : BodyScalarKindsAligned (fn.params.toList ++ fn.locals.toList) tail := by
        cases skip <;> simpa only [BodyScalarKindsAligned] using bodyScal
      have hBN : BodyNonUInt8Aligned (fn.params.toList ++ fn.locals.toList) tail := by
        cases skip <;> simpa only [BodyNonUInt8Aligned] using bodyNonU8
      have hUB : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders tail) := by
        cases skip <;> simpa only [ImpureHygiene.codeBinders] using uniqueBinders
      have hED : EnvDisjoint sc.env (ImpureHygiene.codeBinders tail) := by
        cases skip <;> simpa only [ImpureHygiene.codeBinders] using envDisj
      have hDL : BodyDefaultLast tail := by
        cases skip <;> simpa only [BodyDefaultLast] using bodyDefLast
      have hJD : JoinsDisjoint sc.joins (ImpureHygiene.codeBinders tail) := by
        cases skip <;> simpa only [ImpureHygiene.codeBinders] using joinsDisj
      have hFS : FrameStack tables mod entry input oracle cache trap src target hosts fn
          initial sc.result vctx labels sc.joins frames ls am
          (ImpureHygiene.codeBinders tail) vLabels flValid.branches := by
        cases skip <;> simpa only [ImpureHygiene.codeBinders] using fstack
      exact ih.1 rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by cases skip <;> (simp_wf; try omega)) hSz))
        (skip_progress_rt skip safe traceEq sourceAt) traceEq worldEq globalsEq kept
        localKindsEq hBS hBN hUB hED hDL hJD joinsAgree compiled emitted image scKinds
        empty heap descriptors ready hFS hValid targetAt
  | @oset x i arg tail b' rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders] at uniqueBinders envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := oset_progress safe traceEq sourceAt
      obtain ⟨objVal, fieldVal, hObj, hArg, fieldNonScalar, hMod, nextState⟩ :=
        source_oset_step rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap := persistentPreserved_modifyCtor hMod
      obtain ⟨fieldCode, fieldKind, restCode, hCompileArg, compiledRest, rfl⟩ :=
        compileCode_oset_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
      obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
      obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
      have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
          ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
        intro idx found'
        cases Option.some.inj (found'.symm.trans found1)
        simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
      have argPrepared : ∃ (w : Word32) (secondInstr : Fir.Wasm.Instruction),
          fieldCode = [secondInstr] ∧ SpecObjectRel am w fieldVal ∧
          (∀ instr2, instruction src fn labels secondInstr = .ok instr2 →
            ∀ k nextRest,
              returnMachine cache trap target.wasmModule hosts.env k
                ⟨store, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
                  (instr2 :: nextRest), frames⟩ =
              .inr ⟨store, .running
                { ls with values := (.i32 (UInt32.ofNat w.value) ::
                    .i32 (UInt32.ofNat a.value) :: ls.values) }
                nextRest, frames⟩) := by
        cases arg with
        | type _ h => nomatch h
        | erased =>
            simp only [Spec.Scope.arg, Except.ok.injEq] at hArg; subst fieldVal
            simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hCompileArg
            obtain ⟨rfl, rfl⟩ := hCompileArg
            refine ⟨Word32.zero, .i32Const .erased 0, rfl, .erased, ?_⟩
            intro instr2 hIns k nextRest
            simp only [instruction, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
            simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def, Word32.zero]
        | fvar y =>
            simp only [Spec.Scope.arg] at hArg
            simp only [compileArg] at hCompileArg
            cases hKind : findLocalKind? ctx.localKinds y with
            | none => simp [hKind] at hCompileArg
            | some fk =>
                simp only [hKind, Except.ok.injEq, Prod.mk.injEq] at hCompileArg
                obtain ⟨rfl, rfl⟩ := hCompileArg
                obtain ⟨cField, localField, relField⟩ := image.reads trivial hArg
                cases cField with
                | word32 w =>
                    have objField := relField.toObjectRel fieldNonScalar
                    obtain ⟨idx2, found2, phys2⟩ := image.physical localField
                    refine ⟨w, .localGet y, rfl, objField, ?_⟩
                    intro instr2 hIns k nextRest
                    simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
                    have get2 : Wasm.Locals.get
                        { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
                        some (.i32 (UInt32.ofNat w.value)) := by
                      simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys2
                    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                      Wasm.execOne.eq_def, get2]
                | word64 _ => cases relField with | uint64 => exact False.elim (fieldNonScalar _ rfl)
                | float32 _ => cases relField with | float32 => exact False.elim (fieldNonScalar _ rfl)
                | float64 _ => cases relField with | float => exact False.elim (fieldNonScalar _ rfl)
      obtain ⟨w, secondInstr, hFC, objField, exec2⟩ := argPrepared
      have emit3 : instructions src fn labels [.localGet x, secondInstr, .call (.runtime (.objectSet i fieldKind))] = .ok first := by
        simpa [hFC] using emitFirst
      obtain ⟨mem, invoke, cursor, postHeap⟩ :=
        objectSetStep_of_heapRel (fieldKind := fieldKind) heap relObj objField hMod
      have done := exec_binary_void_call (op := .objectSet i fieldKind)
        (hf := objectSetFn i fieldKind) (isAtomic := hostedAtomic)
        (trace := fun s => s.host.runtime.trace) (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        (rest := last ++ outer) (frames := frames)
        adapted resolved emit3 rfl rfl rfl load1 exec2 invoke (fun _ => rfl)
      rw [List.append_assoc] at targetAt
      have later := atTime_add_of_returnMachine targetAt done
      have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextState
      have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
          WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
        intro wb; unfold WithinCharge at wb ⊢
        change mem.heapCursor ≤ _
        rw [cursor, heapBytes_modifyCtor (fun c c' ok => by
          unfold Spec.ensure at ok
          split at ok
          · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok; subst c'; simp
          · simp [bind, Except.bind] at ok) hMod]
        exact wb
      obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
      have hSimple : ∀ j ∈ (.localGet x :: fieldCode ++ [.call (.runtime (.objectSet i fieldKind))]),
          j.hasSimpleFallthrough := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · trivial
        · rcases List.mem_append.mp hj' with hA | hB
          · exact compileArg_all_simple hCompileArg j hA
          · simp at hB; subst j; trivial
      have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple hSimple h1
      cases hFt : f1.fallthrough with
      | none => simp [hFt] at hSome
      | some s' =>
          rw [hFt] at h2
          rw [hBr1, List.nil_append] at hBrEq
          exact RunOutcome.prepend (rt' := { rt with heap := next.rt.heap }) (store' := replaceHeap store mem) persStep (.refl _) rfl rfl chargeKeep <|
            ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
              reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
              uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiledRest emittedRest image
              scKinds empty postHeap descriptors rfl
              (hBrEq ▸ fstack) h2 later
  | @uset x i y tail b' rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders] at uniqueBinders envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := uset_progress safe traceEq sourceAt
      obtain ⟨objVal, u, hObj, hY, hMod, nextState⟩ := source_uset_step rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap := persistentPreserved_modifyCtor hMod
      obtain ⟨restCode, compiledRest, rfl⟩ := compileCode_uset_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
      obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
      obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
      have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
          ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
        intro idx found'
        cases Option.some.inj (found'.symm.trans found1)
        simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
      obtain ⟨cY, localY, relY⟩ := image.reads trivial hY
      cases relY with
      | usize _ =>
          obtain ⟨idx2, found2, phys2⟩ := image.physical localY
          have exec2 : ∀ instr2, instruction src fn labels (.localGet y) = .ok instr2 →
              ∀ k nextRest,
                returnMachine cache trap target.wasmModule hosts.env k
                  ⟨store, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
                    (instr2 :: nextRest), frames⟩ =
                .inr ⟨store, .running
                  { ls with values := (.i32 (UInt32.ofBitVec u) ::
                      .i32 (UInt32.ofNat a.value) :: ls.values) }
                  nextRest, frames⟩ := by
            intro instr2 hIns k nextRest
            simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
            have get2 : Wasm.Locals.get
                { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
                some (.i32 (UInt32.ofBitVec u)) := by
              simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32_value] using phys2
            simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
              Wasm.execOne.eq_def, get2]
          obtain ⟨mem, invoke, cursor, postHeap⟩ := usizeSetStep_of_heapRel heap relObj hMod
          have done := exec_binary_void_call (op := .usizeSet i) (hf := usizeSetFn i)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ outer) (frames := frames)
            adapted resolved emitFirst rfl rfl rfl load1 exec2 invoke (fun _ => rfl)
          rw [List.append_assoc] at targetAt
          have later := atTime_add_of_returnMachine targetAt done
          have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextState
          have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
              WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
            intro wb; unfold WithinCharge at wb ⊢
            change mem.heapCursor ≤ _
            rw [cursor, heapBytes_modifyCtor (fun c c' ok => by
              obtain ⟨_, _, ok⟩ := Spec.bind_ok ok; cases ok; simp) hMod]
            exact wb
          obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
          have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
            (fun j hj => by simp at hj; rcases hj with rfl | rfl | rfl <;> trivial) h1
          cases hFt : f1.fallthrough with
          | none => simp [hFt] at hSome
          | some s' =>
              rw [hFt] at h2
              rw [hBr1, List.nil_append] at hBrEq
              exact RunOutcome.prepend (rt' := { rt with heap := next.rt.heap }) (store' := replaceHeap store mem) persStep (.refl _) rfl rfl chargeKeep <|
                ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                  reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
                  uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiledRest emittedRest image
                  scKinds empty postHeap descriptors rfl
                  (hBrEq ▸ fstack) h2 later
  | @sset x width offset y ty tail b' rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders] at uniqueBinders envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := sset_progress safe traceEq sourceAt
      obtain ⟨objVal, sv, hObj, hY, notUSize, hMod, nextState⟩ := source_sset_step rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap := persistentPreserved_modifyCtor hMod
      obtain ⟨fieldKind, restCode, hFindY, compiledRest, rfl⟩ := compileCode_sset_inv compiled
      have hKindEq : fieldKind = (scalarKind sv.type).abiKind := by
        rw [localKindsEq] at hFindY
        exact Option.some.inj (hFindY.symm.trans (scKinds.1 y sv hY))
      subst hKindEq
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
      obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
      obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
      have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
          ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
        intro idx found'
        cases Option.some.inj (found'.symm.trans found1)
        simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
      obtain ⟨cY, localY, relY⟩ := image.reads trivial hY
      obtain ⟨idx2, found2, phys2⟩ := image.physical localY
      have exec2 : ∀ instr2, instruction src fn labels (.localGet y) = .ok instr2 →
          ∀ k nextRest,
            returnMachine cache trap target.wasmModule hosts.env k
              ⟨store, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
                (instr2 :: nextRest), frames⟩ =
            .inr ⟨store, .running
              { ls with values := (physicalOfLane cY.toLaneValue ::
                  .i32 (UInt32.ofNat a.value) :: ls.values) }
              nextRest, frames⟩ := by
        intro instr2 hIns k nextRest
        simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
        have get2 : Wasm.Locals.get
            { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
            some (physicalOfLane cY.toLaneValue) := phys2
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def, get2]
      obtain ⟨mem, invoke, cursor, postHeap⟩ := scalarSetStep_of_heapRel heap relObj relY hMod
      have hostSel : FirTalos.Concrete.hostFn? (.scalarSet width offset (scalarKind sv.type).abiKind) =
          some (scalarSetFn width offset (scalarKind sv.type).abiKind) := by
        cases hT : sv.type with
        | usize => exact False.elim (notUSize hT)
        | uint8 | uint16 | uint32 | uint64 | float32 | float => rfl
      have done := exec_binary_void_call (op := .scalarSet width offset (scalarKind sv.type).abiKind)
        (hf := scalarSetFn width offset (scalarKind sv.type).abiKind)
        (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
        (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
        (rest := last ++ outer) (frames := frames)
        adapted resolved emitFirst hostSel rfl rfl load1 exec2 invoke (fun _ => rfl)
      rw [List.append_assoc] at targetAt
      have later := atTime_add_of_returnMachine targetAt done
      have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextState
      have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
          WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
        intro wb; unfold WithinCharge at wb ⊢
        change mem.heapCursor ≤ _
        rw [cursor, heapBytes_modifyCtor (fun _ _ ok => ctor_write_sizes ok) hMod]
        exact wb
      obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
      have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
        (fun j hj => by simp at hj; rcases hj with rfl | rfl | rfl <;> trivial) h1
      cases hFt : f1.fallthrough with
      | none => simp [hFt] at hSome
      | some s' =>
          rw [hFt] at h2
          rw [hBr1, List.nil_append] at hBrEq
          exact RunOutcome.prepend (rt' := { rt with heap := next.rt.heap }) (store' := replaceHeap store mem) persStep (.refl _) rfl rfl chargeKeep <|
            ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
              reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
              uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiledRest emittedRest image
              scKinds empty postHeap descriptors rfl
              (hBrEq ▸ fstack) h2 later
  | @setTag x tag tail b' rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders] at uniqueBinders envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := setTag_progress safe traceEq sourceAt
      obtain ⟨objVal, fits, hObj, hMod, nextState⟩ := source_setTag_step rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap := persistentPreserved_modifyCtor hMod
      obtain ⟨restCode, compiledRest, rfl⟩ := compileCode_setTag_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
      obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
      obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
      have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
          ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
        intro idx found'
        cases Option.some.inj (found'.symm.trans found1)
        simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
      obtain ⟨mem, invoke, cursor, postHeap⟩ := setTagStep_of_heapRel fits heap relObj hMod
      have done := exec_unary_void_call (op := .setTag tag) (hf := setTagFn tag)
        (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
        (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
        (rest := last ++ outer) (frames := frames)
        adapted resolved emitFirst rfl rfl rfl load1 invoke (fun _ => rfl)
      rw [List.append_assoc] at targetAt
      have later := atTime_add_of_returnMachine targetAt done
      have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextState
      have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
          WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
        intro wb; unfold WithinCharge at wb ⊢
        change mem.heapCursor ≤ _
        rw [cursor, heapBytes_modifyCtor (fun _ _ ok => by cases ok; exact ⟨rfl, rfl, rfl⟩) hMod]
        exact wb
      obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
      have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
        (fun j hj => by simp at hj; rcases hj with rfl | rfl <;> trivial) h1
      cases hFt : f1.fallthrough with
      | none => simp [hFt] at hSome
      | some s' =>
          rw [hFt] at h2
          rw [hBr1, List.nil_append] at hBrEq
          exact RunOutcome.prepend (rt' := { rt with heap := next.rt.heap }) (store' := replaceHeap store mem) persStep (.refl _) rfl rfl chargeKeep <|
            ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
              reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
              uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiledRest emittedRest image
              scKinds empty postHeap descriptors rfl
              (hBrEq ▸ fstack) h2 later
  | @del x tail b' rest =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      simp only [ImpureHygiene.codeBinders] at uniqueBinders envDisj joinsDisj fstack
      obtain ⟨next, step⟩ := del_progress safe traceEq sourceAt
      obtain ⟨objVal, hObj, nonScalar, hDel, nextState⟩ := source_del_step rfl step
      have persStep : PersistentPreserved rt.heap next.rt.heap := persistentPreserved_del hDel
      obtain ⟨restCode, compiledRest, rfl⟩ := compileCode_del_inv compiled
      obtain ⟨first, last, emitFirst, emittedRest, rfl⟩ := split_program emitted
      obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
      cases cObj with
      | word32 a =>
          have objRel := relObj.toObjectRel nonScalar
          obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
          have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
              ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
            intro idx found'
            cases Option.some.inj (found'.symm.trans found1)
            simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
          obtain ⟨mem, invoke, cursor, postHeap⟩ := deleteStep_of_objectRel heap objRel hDel
          have done := exec_unary_void_call (op := .delete) (hf := deleteFn)
            (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
            (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
            (rest := last ++ outer) (frames := frames)
            adapted resolved emitFirst rfl rfl rfl load1 invoke (fun _ => rfl)
          rw [List.append_assoc] at targetAt
          have later := atTime_add_of_returnMachine targetAt done
          have reachedNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code sc tail, [], { rt with heap := next.rt.heap }⟩ := by
            rw [Spec.atTime, sourceAt]; dsimp only; rw [step]; exact congrArg Sum.inr nextState
          have chargeKeep : WithinCharge store.host.runtime.heap rt.heap →
              WithinCharge (replaceHeap store mem).host.runtime.heap next.rt.heap := by
            intro wb; unfold WithinCharge at wb ⊢
            change mem.heapCursor ≤ _
            rw [cursor, heapBytes_del hDel]; exact wb
          obtain ⟨f1, f2, h1, h2, _, hBrEq⟩ := checkInstructions_append_ok hValid
          have ⟨hSome, hBr1⟩ := checkInstructions_fallthrough_some_of_all_simple
            (fun j hj => by simp at hj; rcases hj with rfl | rfl <;> trivial) h1
          cases hFt : f1.fallthrough with
          | none => simp [hFt] at hSome
          | some s' =>
              rw [hFt] at h2
              rw [hBr1, List.nil_append] at hBrEq
              exact RunOutcome.prepend (rt' := { rt with heap := next.rt.heap }) (store' := replaceHeap store mem) persStep (.refl _) rfl rfl chargeKeep <|
                ih.1 (store := replaceHeap store mem) rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                  reachedNext traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
                  uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiledRest emittedRest image
                  scKinds empty postHeap descriptors rfl
                  (hBrEq ▸ fstack) h2 later
      | word64 _ => cases relObj with | uint64 => exact False.elim (nonScalar _ rfl)
      | float32 _ => cases relObj with | float32 => exact False.elim (nonScalar _ rfl)
      | float64 _ => cases relObj with | float => exact False.elim (nonScalar _ rfl)
  | @casesUInt8 cs b' altsOk =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      obtain ⟨next, step⟩ := cases_progress safe traceEq sourceAt
      -- Decompose the source `cases` step
      have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc (.cases cs), [], rt⟩ = .ok (.inr next) := by
        unfold Spec.step at step; split at step <;> cases step; assumption
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      obtain ⟨discrVal, hGetDiscr, run⟩ := Spec.bind_ok run
      obtain ⟨tag, hDiscr, run⟩ := Spec.bind_ok run
      obtain ⟨alt, hFindAlt, run⟩ := Spec.bind_ok run
      have hAltFind : cs.alts.toList.find? (fun
          | .ctorAlt i _ => i.cidx == tag
          | .default _ => true) = some alt := by
        unfold Spec.need at hFindAlt
        split at hFindAlt
        · rename_i a hF
          cases hFindAlt
          cases hAltsArr : cs.alts with
          | mk l =>
              rw [hAltsArr] at hF
              simp at hF
              refine Eq.trans ?_ hF
              congr 1
        · cases hFindAlt
      have hNextEq : next = ⟨.code sc alt.getCode, [], rt⟩ := by
        cases alt with
        | default _ => cases run; rfl
        | alt _ _ _ h => nomatch h
        | ctorAlt info _ =>
            obtain ⟨_, _, hR⟩ := Spec.bind_ok run; cases hR; rfl
      have reachedArm : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code sc alt.getCode, [], rt⟩ := by
        rw [Spec.atTime, sourceAt]; dsimp only; rw [step, hNextEq]
      -- Decompose `compileCode` and `instructions` via `CodeAdapted.cases_eq`
      have adaptedCase : CodeAdapted ctx src fn labels (.cases cs) program :=
        ⟨code, compiled, emitted⟩
      obtain ⟨fallback, hFbCompiled, hChain⟩ := CodeAdapted.cases_eq adaptedCase
      have hUbAlts : ImpureHygiene.BinderNamesUnique (ImpureHygiene.altsBinders cs.alts.toList) := by
        simpa [ImpureHygiene.codeBinders] using uniqueBinders
      have hEdAlts : EnvDisjoint sc.env (ImpureHygiene.altsBinders cs.alts.toList) := by
        simpa [ImpureHygiene.codeBinders] using envDisj
      have hJdAlts : JoinsDisjoint sc.joins (ImpureHygiene.altsBinders cs.alts.toList) := by
        simpa [ImpureHygiene.codeBinders] using joinsDisj
      have hFsAlts : FrameStack tables mod entry input oracle cache trap src target hosts fn
          initial sc.result vctx labels sc.joins frames ls am
          (ImpureHygiene.altsBinders cs.alts.toList) vLabels flValid.branches := by
        simpa [ImpureHygiene.codeBinders] using fstack
      obtain ⟨fb2, hFb2, hChainComp⟩ := compileCode_cases_inv compiled
      have hFbEq : fb2 = fallback := Except.ok.inj (hFb2.symm.trans hFbCompiled)
      subst hFbEq
      exact ih.2 altsOk (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by cases cs with | mk _ _ _ alts => cases alts; simp only [Fir.LeanIR.CoreBodies.cases_alts_mk]; simp_wf; omega) hSz))
        reachedArm traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
        hUbAlts hEdAlts bodyDefLast hJdAlts joinsAgree hGetDiscr hDiscr hAltFind hFbCompiled
        hChainComp hChain image scKinds empty heap descriptors ready hFsAlts
        hValid targetAt
  | @jp jd k bBody bCont keptParams bodyRR contRR =>
      simp only [BodyScalarKindsAligned] at bodyScal
      simp only [BodyNonUInt8Aligned] at bodyNonU8
      simp only [BodyDefaultLast] at bodyDefLast
      -- Split `BinderNamesUnique` across `jd.fvarId :: (paramIds jd.params ++ codeBinders jd.value ++ codeBinders k)`
      have hUbSplit : (∀ y ∈ ImpureHygiene.paramIds jd.params ++ ImpureHygiene.codeBinders jd.value ++
            ImpureHygiene.codeBinders k, jd.fvarId.name ≠ y.name) ∧
          ImpureHygiene.BinderNamesUnique (ImpureHygiene.paramIds jd.params) ∧
          ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders jd.value) ∧
          ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders k) ∧
          (∀ p ∈ jd.params.toList, ∀ y ∈ ImpureHygiene.codeBinders jd.value, p.fvarId.name ≠ y.name) ∧
          (∀ x ∈ ImpureHygiene.paramIds jd.params ++ ImpureHygiene.codeBinders jd.value,
            ∀ y ∈ ImpureHygiene.codeBinders k, x.name ≠ y.name) := by
        simp only [ImpureHygiene.codeBinders, ImpureHygiene.BinderNamesUnique, List.pairwise_cons] at uniqueBinders
        have h1 := List.pairwise_append.mp uniqueBinders.2
        have h2 := List.pairwise_append.mp h1.1
        refine ⟨uniqueBinders.1, h2.1, h2.2.1, h1.2.1, ?_, h1.2.2⟩
        intro p hp y hy
        exact h2.2.2 p.fvarId (List.mem_map.mpr ⟨p, hp, rfl⟩) y hy
      have hParamsNodup : (jd.params.toList.map (·.fvarId.name)).Nodup := by
        have hP := hUbSplit.2.1
        simp only [ImpureHygiene.paramIds, ImpureHygiene.BinderNamesUnique, List.pairwise_map] at hP
        exact List.pairwise_map.mpr hP
      -- Decompose `compileCode` and `CodeAdapted.jp_eq`
      have adaptedJp : CodeAdapted ctx src fn labels (.jp jd k) program :=
        ⟨code, compiled, emitted⟩
      obtain ⟨entryProg, bodyProg, ⟨entryCode, hEntryComp, hEntryEmit⟩,
        ⟨bodyCode, hBodyComp, hBodyEmit⟩, rfl⟩ := CodeAdapted.jp_eq adaptedJp
      obtain ⟨eC, bC, hEC, hBC, hCodeEq⟩ := compileCode_jp_inv compiled
      have hECEq : eC = entryCode := Except.ok.inj (hEC.symm.trans hEntryComp)
      have hBCEq : bC = bodyCode := Except.ok.inj (hBC.symm.trans hBodyComp)
      subst eC; subst bC; subst hCodeEq
      -- Decompose `hValid` on `.block jd.fvarId entryCode :: bodyCode`
      rw [Fir.Wasm.checkInstructions_cons] at hValid
      cases hBlk : Fir.Wasm.checkInstruction { vctx with labels := vLabels } (some sValid)
          (.block jd.fvarId entryCode) with
      | error _ => simp [hBlk, bind, Except.bind] at hValid
      | ok fBlk =>
          simp only [hBlk, bind, Except.bind] at hValid
          cases hRestFl : Fir.Wasm.checkInstructions { vctx with labels := vLabels } fBlk.fallthrough bodyCode with
          | error _ => simp [hRestFl] at hValid
          | ok fBody =>
              simp only [hRestFl, pure, Except.pure, Except.ok.injEq] at hValid
              subst flValid
              unfold Fir.Wasm.checkInstruction at hBlk
              obtain ⟨fEntry, hEntryFlow, hBlkRest⟩ := Concrete.validator_bind_ok hBlk
              have hBlkEq : ∃ normal : Bool,
                  fBlk = { fallthrough := if normal || fEntry.branches.any (·.name == jd.fvarId.name) then some sValid else none,
                           branches := fEntry.branches.filter (·.name != jd.fvarId.name) } := by
                cases hFtE : fEntry.fallthrough with
                | none =>
                    simp only [hFtE, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hBlkRest
                    exact ⟨false, hBlkRest.symm⟩
                | some actual =>
                    simp only [hFtE] at hBlkRest
                    split at hBlkRest
                    · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hBlkRest
                      exact ⟨true, hBlkRest.symm⟩
                    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hBlkRest
              obtain ⟨normal, rfl⟩ := hBlkEq
              -- Source step for `.jp jd k`
              have reachedCont : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod entry input.args input.rt) (n + 1) =
                  .inr ⟨.code { sc with joins := (jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins } k,
                    [], rt⟩ := by
                rw [Spec.atTime, sourceAt]
                simp [Spec.step, Spec.advance, Spec.runCode, bind, Except.bind, pure, Except.pure]
              -- Target step for `.block 0 0 entryProg :: (bodyProg ++ outer)`
              have targetCont : atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 1) =
                  .inr ⟨store, .running ls (entryProg ++ []),
                    .label 0 [] (bodyProg ++ outer) :: frames⟩ := by
                rw [atTime_succ, targetAt]
                simp [returnMachine, targetStepWithTerminal, empty]
              -- Binder subsets and disjointness
              have hKSub : ∀ x ∈ ImpureHygiene.codeBinders k, x ∈ ImpureHygiene.codeBinders (.jp jd k) :=
                fun x hx => by simp [ImpureHygiene.codeBinders, hx]
              have hParamsSub : ∀ p ∈ jd.params.toList, p.fvarId ∈ ImpureHygiene.codeBinders (.jp jd k) :=
                fun p hp => by
                  simp only [ImpureHygiene.codeBinders, ImpureHygiene.paramIds]
                  exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))))
              have hBodySub : ∀ x ∈ ImpureHygiene.codeBinders jd.value,
                  x ∈ ImpureHygiene.codeBinders (.jp jd k) :=
                fun x hx => by simp [ImpureHygiene.codeBinders, hx]
              have hDisjParams : ∀ y, (sc.env.lookup y).isSome → ∀ p ∈ jd.params.toList,
                  y.name ≠ p.fvarId.name := fun y hy p hp =>
                envDisj y hy p.fvarId (hParamsSub p hp)
              have hDisjK : EnvDisjoint sc.env (ImpureHygiene.codeBinders k) :=
                fun y hy b hb => envDisj y hy b (hKSub b hb)
              have hDisjBody : EnvDisjoint sc.env (ImpureHygiene.codeBinders jd.value) :=
                fun y hy b hb => envDisj y hy b (hBodySub b hb)
              have hJoinsDisjBody : JoinsDisjoint sc.joins (ImpureHygiene.codeBinders jd.value) :=
                fun l hl b hb => joinsDisj l hl b (hBodySub b hb)
              have hJoinsDisjK : JoinsDisjoint ((jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins)
                  (ImpureHygiene.codeBinders k) := by
                intro l hl b hb
                simp only [List.lookup] at hl
                cases hEq : (l == jd.fvarId) with
                | true =>
                    have hL : l = jd.fvarId := fvar_eq_of_beq hEq
                    rw [hL]
                    exact hUbSplit.1 b (List.mem_append.mpr (.inr hb))
                | false =>
                    simp only [hEq] at hl
                    exact joinsDisj l hl b (hKSub b hb)
              -- Join-table agreement for both `k` and `jd.value` under `joinCtx`
              let joinCtx := { ctx with joins := (jd.fvarId, jd) :: ctx.joins }
              have hJoinsAgreeK : ∀ j jc,
                  ((jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins).lookup j = some jc →
                  findJoinPoint? joinCtx.joins j = some jc.decl := by
                intro j jc hLk
                simp only [List.lookup] at hLk
                cases hEq : (j == jd.fvarId) with
                | true =>
                    rw [hEq] at hLk
                    cases hLk
                    have hJ : j = jd.fvarId := fvar_eq_of_beq hEq
                    simp [joinCtx, findJoinPoint?, hJ]
                | false =>
                    rw [hEq] at hLk
                    have hNe : jd.fvarId.name ≠ j.name := by
                      intro hN
                      have hFVar : j = jd.fvarId := by
                        cases j with
                        | mk n1 =>
                            cases jd with
                            | mk f1 _ _ _ _ =>
                                cases f1 with
                                | mk n2 => dsimp only at hN; exact congrArg FVarId.mk hN.symm
                      rw [hFVar, fvar_beq_self] at hEq; cases hEq
                    simp only [joinCtx, findJoinPoint?, beq_eq_false_iff_ne.mpr hNe]
                    exact joinsAgree j jc hLk
              have hJoinsAgreeBody : ∀ j jc,
                  sc.joins.lookup j = some jc →
                  findJoinPoint? joinCtx.joins j = some jc.decl := by
                intro j jc hLk
                have hSome : (sc.joins.lookup j).isSome = true := by simp [hLk]
                have hNe : j.name ≠ jd.fvarId.name :=
                  joinsDisj j hSome jd.fvarId (by simp [ImpureHygiene.codeBinders])
                simp only [joinCtx, findJoinPoint?, beq_eq_false_iff_ne.mpr (Ne.symm hNe), ↓reduceIte]
                exact joinsAgree j jc hLk
              -- Branch pass-through and caught-body validation
              have hPassBrs : ∀ l ∈ fEntry.branches,
                  l.name = jd.fvarId.name ∨
                  l ∈ (fEntry.branches.filter (·.name != jd.fvarId.name) ++ fBody.branches) := by
                intro l hl
                by_cases hEq : l.name = jd.fvarId.name
                · exact .inl hEq
                · refine .inr (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hl, ?_⟩)))
                  simp [hEq]
              have hBodyCaught : (∃ l ∈ fEntry.branches, l.name = jd.fvarId.name) →
                  ∃ s fl, Fir.Wasm.checkInstructions { vctx with labels := vLabels } (some s) bodyCode = .ok fl ∧
                    (∀ l ∈ fl.branches, l ∈ (fEntry.branches.filter (·.name != jd.fvarId.name) ++ fBody.branches)) := by
                rintro ⟨l, hl, hEq⟩
                have hAny : (fEntry.branches.any (·.name == jd.fvarId.name)) = true :=
                  List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr hEq⟩
                simp only [hAny, Bool.or_true, ↓reduceIte] at hRestFl
                exact ⟨sValid, fBody, hRestFl, fun x hx => List.mem_append.mpr (.inr hx)⟩
              -- Join frame with continuation `ihBody` calling `bodyRR.run_or_exhaust`
              have hJoinFS : FrameStack tables mod entry input oracle cache trap src target hosts fn
                  initial sc.result vctx (some jd.fvarId :: labels)
                  ((jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins)
                  (.label 0 [] (bodyProg ++ outer) :: frames) ls am
                  (ImpureHygiene.codeBinders k)
                  ({ fvarId := jd.fvarId, stack? := some sValid } :: vLabels) fEntry.branches :=
                .join fstack hKSub hParamsSub hBodySub hPassBrs keptParams hParamsNodup hDisjParams
                  hDisjK image scKinds bodyScal.1 bodyNonU8.1 hUbSplit.2.2.2.2.1 hDisjBody
                  hBodyCaught
                  (fun hAt' hTr' hW' hGl' hImg' hKds' hED' hEmp' hHeap' hDesc' hRdy' hFS' hVal' hTgt' =>
                    ih.1 (ctx := joinCtx) bodyRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by cases jd; simp only [Fir.LeanIR.CoreBodies.funDecl_value_mk]; simp_wf; omega) hSz))
                      hAt' hTr' hW' hGl' kept localKindsEq bodyScal.2.1 bodyNonU8.2.1
                      hUbSplit.2.2.1 hED' bodyDefLast.1 hJoinsDisjBody hJoinsAgreeBody
                      hBodyComp hBodyEmit hImg' hKds' hEmp' hHeap' hDesc' hRdy'
                      hFS' hVal' hTgt')
              -- Continue executing `k` inside the block!
              let imgK : LocalImage am { sc with joins := (jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins }
                  (fun _ => True) fn ls := {
                locals := image.locals
                shape := image.shape
                reads := image.reads
                physical := image.physical
              }
              have scKindsK : ScopeKindsAligned (fn.params.toList ++ fn.locals.toList)
                  { sc with joins := (jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins } :=
                ⟨scKinds.1, scKinds.2⟩
              exact ih.1 (ctx := joinCtx) (outer := []) contRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                reachedCont traceEq worldEq globalsEq kept localKindsEq bodyScal.2.2 bodyNonU8.2.2
                hUbSplit.2.2.2.1 hDisjK bodyDefLast.2 hJoinsDisjK hJoinsAgreeK
                hEntryComp hEntryEmit imgK scKindsK empty heap descriptors ready
                hJoinFS hEntryFlow targetCont
  | @jmp j args =>
      obtain ⟨next, step⟩ := jmp_progress safe traceEq sourceAt
      -- Decompose the source `.jmp j args` step
      have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc (.jmp j args), [], rt⟩ = .ok (.inr next) := by
        unfold Spec.step at step; split at step <;> cases step; assumption
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      obtain ⟨jc, hNeedJc, run⟩ := Spec.bind_ok run
      have hLkJc : sc.joins.lookup j = some jc := by
        unfold Spec.need at hNeedJc; split at hNeedJc <;> cases hNeedJc; assumption
      obtain ⟨argVals, hMapArgs, run⟩ := Spec.bind_ok run
      obtain ⟨env', hBind, run⟩ := Spec.bind_ok run
      cases run
      -- Extract `j ∈ flValid.branches` from `hValid` and `compileJump_prefix_simple`
      have hJumpComp := compileCode_jmp_inv compiled
      have hInBr : j ∈ flValid.branches := by
        obtain ⟨pre, hPreEq, hPreSimple⟩ := compileJump_prefix_simple hJumpComp
        subst hPreEq
        obtain ⟨fPre, fBr, hPreV, hBrV, _, hBrEq⟩ := checkInstructions_append_ok hValid
        have ⟨hSome, _⟩ := checkInstructions_fallthrough_some_of_all_simple hPreSimple hPreV
        cases hFt : fPre.fallthrough with
        | none => simp [hFt] at hSome
        | some s' =>
            rw [hFt] at hBrV
            rw [Fir.Wasm.checkInstructions_cons] at hBrV
            cases h1 : Fir.Wasm.checkInstruction { vctx with labels := vLabels } (some s') (.br j) with
            | error _ => simp [h1, bind, Except.bind] at hBrV
            | ok f1 =>
                simp only [h1, bind, Except.bind, Fir.Wasm.checkInstructions, pure, Except.pure,
                  Except.ok.injEq] at hBrV
                subst fBr
                unfold Fir.Wasm.checkInstruction at h1
                cases hFL : ({ vctx with labels := vLabels } : Fir.Wasm.CheckContext).findLabel? j with
                | none => simp [hFL, throw, throwThe, MonadExceptOf.throw] at h1
                | some tgt =>
                    simp only [hFL] at h1
                    cases hTS : tgt.stack? with
                    | none => simp [hTS, throw, throwThe, MonadExceptOf.throw] at h1
                    | some exp =>
                        simp only [hTS] at h1
                        by_cases hEqS : Fir.Wasm.stackEquivalent s' exp = true
                        · simp only [hEqS, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h1
                          subst f1
                          rw [hBrEq]; simp
                        · simp [hEqS, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      -- Look up `j` in `fstack` and `ctx.joins`
      have hFJ := joinsAgree j jc hLkJc
      obtain ⟨pf, of, oL, oBd, oVL, oB, bP, jO, bC, sB, flB, hFL, hLblPf, hFrEq,
        hPSub, hBSub, hKP, hND, hDP, hBED, hJBD, ⟨hJcImg⟩, hJcKds, hPS, hPN, hBF, hBFSub, hOuterFS, hIH⟩ :=
        fstack.lookupJoin hLkJc hInBr
      -- Execute argument loads and reverse `localSet`s
      obtain ⟨out, depth, steps, hDepthEq, hOutVals, hOutPL, hOutLL, hOutPres, ⟨hOutImg⟩, hAtBr⟩ :=
        exec_jump_args_and_sets hFJ hKP hND hDP hMapArgs hBind hJumpComp emitted image hJcImg empty targetAt
      have hDepthLen : depth = pf.length := Option.some.inj (hDepthEq.symm.trans hFL)
      subst hDepthLen
      -- Execute `.br pf.length` unwinding `pf` to `bP ++ jO`
      rw [hFrEq] at hAtBr
      have hAtBody := exec_br_frames hLblPf hOutVals hAtBr
      have hReachedBody : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (n + 1) =
          .inr ⟨.code ⟨env', jc.joins, sc.result⟩ jc.decl.value, [], rt⟩ := by
        rw [Spec.atTime, sourceAt]; exact step
      have hOutKinds := scopeKindsAligned_bindParams hJcKds hKP hPS hPN hBind
      have hOutEnvDisj : EnvDisjoint env' (ImpureHygiene.codeBinders jc.decl.value) := by
        obtain ⟨_, pairs, rfl, hInfo⟩ := bindParams_list_eq hBind
        obtain ⟨hEnvEq, _⟩ := hInfo hKP
        intro y hy b hb
        rw [hEnvEq] at hy
        have hSplit : ∀ {α : Type} (l1 l2 : List (FVarId × α)) (x : FVarId),
            ((l1 ++ l2).lookup x).isSome = true →
            (l1.lookup x).isSome = true ∨ (l2.lookup x).isSome = true := by
          intro α l1 l2 x h
          induction l1 with
          | nil => exact .inr h
          | cons q qs ih =>
              simp only [List.cons_append, List.lookup] at h ⊢
              cases hQ : (x == q.1) with
              | false => simp only [hQ] at h; exact ih h
              | true => exact .inl rfl
        rcases hSplit _ _ y hy with hInP | hInJc
        · cases hLkP : ((jc.decl.params.toList.zip argVals.toList).reverse.map fun q => (q.1.fvarId, q.2)).lookup y with
          | none => rw [hLkP] at hInP; cases hInP
          | some w =>
              have hMem := mem_of_lookup_fvar_eq_some hLkP
              obtain ⟨q, hQM, hQE⟩ := List.mem_map.mp hMem
              have hPIn := (List.of_mem_zip (List.mem_reverse.mp hQM)).1
              have hYEq : y = q.1.fvarId := (congrArg Prod.fst hQE).symm
              rw [hYEq]; exact hBED q.1 hPIn b hb
        · exact hJBD y hInJc b hb
      exact hIH hReachedBody traceEq worldEq globalsEq hOutImg hOutKinds hOutEnvDisj
        hOutVals heap descriptors ready
        (((hOuterFS.updateMany hPSub hOutPres hOutPL hOutLL).shrinkBinders hBSub).shrinkBrs hBFSub)
        hBF hAtBody }
      · intro alts b n time sc rt ctx discr discrVal tag alt fallback code labels program outer frames
          store ls am vLabels sValid flValid altsOk hSz reachedArm traceEq worldEq globalsEq kept
          localKindsEq altsScal altsNonU8 uniqueAlts envDisj altsDefLast joinsDisj joinsAgree hGetDiscr
          hDiscr hFindAlt hFbCompiled hChainComp hChain image scKinds empty heap descriptors ready
          fstack hValid targetAt
        { cases altsOk with
  | nil => simp at hFindAlt
  | @default armCode rest bArm bRest armRR moreRR =>
      simp only [AltsDefaultLast] at altsDefLast
      obtain ⟨rfl, hArmDef⟩ := altsDefLast
      simp only [AltsScalarKindsAligned,
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at altsScal
      simp only [AltsNonUInt8Aligned,
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at altsNonU8
      simp only [List.find?, Option.some.injEq] at hFindAlt
      subst alt
      simp only [
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at reachedArm
      have hArmComp : compileCode ctx armCode = .ok fallback := by
        unfold compileCaseFallback compileCaseFallbackWithM at hFbCompiled
        simpa [isDefaultAlt] using hFbCompiled
      have hCodeEq : code = fallback := by
        change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx discr)
          discr [.default armCode] fallback = .ok code at hChainComp
        rw [compileCaseChainWithM.eq_def] at hChainComp
        dsimp only at hChainComp
        rw [compileCaseChainWithM.eq_def] at hChainComp
        simp only [pure, Except.pure, Except.ok.injEq] at hChainComp
        exact hChainComp.symm
      subst code
      have hEmitArm : instructions src fn labels fallback = .ok program :=
        CaseChainAdapted.nil_eq (CaseChainAdapted.default_eq hChain)
      have hBindEq : ImpureHygiene.altsBinders [.default armCode] = ImpureHygiene.codeBinders armCode := by
        simp [ImpureHygiene.altsBinders, ImpureHygiene.altBinders,
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
      rw [hBindEq] at uniqueAlts envDisj joinsDisj fstack
      exact ih.1 armRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz)) reachedArm
        traceEq worldEq globalsEq kept localKindsEq altsScal.1 altsNonU8.1
        uniqueAlts envDisj hArmDef joinsDisj joinsAgree hArmComp hEmitArm image scKinds empty
        heap descriptors ready fstack hValid targetAt
  | @ctor info armCode rest bArm bRest fit notRef armRR moreRR =>
      simp only [AltsDefaultLast] at altsDefLast
      simp only [AltsScalarKindsAligned,
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at altsScal
      simp only [AltsNonUInt8Aligned,
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at altsNonU8
      have hBindSplit : ImpureHygiene.altsBinders (.ctorAlt info armCode :: rest) =
          ImpureHygiene.codeBinders armCode ++ ImpureHygiene.altsBinders rest := by
        simp [ImpureHygiene.altsBinders, ImpureHygiene.altBinders,
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
      have hArmSub : ∀ x ∈ ImpureHygiene.codeBinders armCode,
          x ∈ ImpureHygiene.altsBinders (.ctorAlt info armCode :: rest) :=
        fun x hx => hBindSplit ▸ List.mem_append.mpr (.inl hx)
      have hRestSub : ∀ x ∈ ImpureHygiene.altsBinders rest,
          x ∈ ImpureHygiene.altsBinders (.ctorAlt info armCode :: rest) :=
        fun x hx => hBindSplit ▸ List.mem_append.mpr (.inr hx)
      have hUbPair := List.pairwise_append.mp (hBindSplit ▸ uniqueAlts)
      have hEdArm : EnvDisjoint sc.env (ImpureHygiene.codeBinders armCode) :=
        fun y hy b hb => envDisj y hy b (hArmSub b hb)
      have hEdRest : EnvDisjoint sc.env (ImpureHygiene.altsBinders rest) :=
        fun y hy b hb => envDisj y hy b (hRestSub b hb)
      have hJdArm : JoinsDisjoint sc.joins (ImpureHygiene.codeBinders armCode) :=
        fun k hk b hb => joinsDisj k hk b (hArmSub b hb)
      have hJdRest : JoinsDisjoint sc.joins (ImpureHygiene.altsBinders rest) :=
        fun k hk b hb => joinsDisj k hk b (hRestSub b hb)
      have hFbRest : compileCaseFallback ctx rest = .ok fallback := by
        unfold compileCaseFallback compileCaseFallbackWithM at hFbCompiled ⊢
        simpa [isDefaultAlt] using hFbCompiled
      -- Case-split on `discrVal` via `Spec.discriminator`!
      cases discrVal with
      | erased => simp [Spec.discriminator] at hDiscr
      | scalar sv =>
          cases sv with
          | uint64 _ | usize _ | float32 _ | float _ =>
              simp [Spec.discriminator] at hDiscr
          | uint8 v =>
              simp only [Spec.discriminator, Except.ok.injEq] at hDiscr
              subst tag
              have hKindU8 : findLocalKind? ctx.localKinds discr = some .uint8 := by
                rw [localKindsEq]; exact scKinds.1 discr (.uint8 v) hGetDiscr
              have hMode : caseDiscriminatorMode ctx discr = .scalarUInt8 := by
                simp [caseDiscriminatorMode, hKindU8]
              -- Decompose `hChain` and `hChainComp` in `.scalarUInt8` mode
              obtain ⟨thenProg, elseProg, discrIdx, ⟨thenCode, hThenComp, hThenEmit⟩,
                hElseChain, hDiscrIdx, rfl⟩ :=
                CaseChainAdapted.scalarUInt8Constructor_eq hMode fit hChain
              have hCodeForm : ∃ elseCode,
                  compileCaseChain ctx discr rest fallback = .ok elseCode ∧
                  code = [.localGet discr, .i32Const .uint8 (UInt32.ofNat info.cidx), .i32Eq,
                    .ifElse thenCode elseCode] := by
                change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx discr)
                  discr (.ctorAlt info armCode :: rest) fallback = .ok code at hChainComp
                rw [compileCaseChainWithM.eq_def] at hChainComp
                simp only [caseConstructorTagFits, hMode, fit, ↓reduceIte, hThenComp, bind, Except.bind] at hChainComp
                cases hEC : compileCaseChainWithM (compileCode ctx) .scalarUInt8 discr rest fallback with
                | error _ => simp [hEC] at hChainComp
                | ok elseCode =>
                    simp only [hEC, pure, Except.pure, Except.ok.injEq] at hChainComp
                    refine ⟨elseCode, ?_, by simpa [caseTagTest, caseTagEq] using hChainComp.symm⟩
                    change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx discr)
                      discr rest fallback = .ok elseCode
                    simpa [hMode] using hEC
              obtain ⟨elseCode, hElseComp, hCodeEq⟩ := hCodeForm
              subst hCodeEq
              obtain ⟨sIn, thenFl, elseFl, hThenValid, hElseValid, hBrEq⟩ :=
                checkInstructions_ifElse_inv
                  (pre := [.localGet discr, .i32Const .uint8 (UInt32.ofNat info.cidx), .i32Eq])
                  (fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl <;> trivial)
                  (by simpa using hValid)
              -- Look up physical value of `discr`
              obtain ⟨cDiscr, locDiscr, relDiscr⟩ := image.reads trivial hGetDiscr
              cases relDiscr with
              | uint8 _ =>
                  obtain ⟨idxD, foundD, physD⟩ := image.physical locDiscr
                  have hIdxEq : discrIdx = idxD := Option.some.inj (hDiscrIdx.symm.trans foundD)
                  subst hIdxEq
                  have hV32 : UInt32.ofNat v.toNat = v.toUInt32 := by
                    apply UInt32.toNat_inj.mp
                    have hvLt : v.toNat < 256 := v.toNat_lt
                    have hSz32 : UInt32.size = 4294967296 := rfl
                    rw [UInt8.toNat_toUInt32, UInt32.toNat_ofNat_of_lt' (by omega : v.toNat < UInt32.size)]
                  have hGetLs : ls.get discrIdx = some (.i32 v.toUInt32) := by
                    rw [← hV32]
                    simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32_value] using physD
                  have hStepTest := atTime_add_of_returnMachine targetAt
                    (scalarUInt8_test_exec_frames (target := target) (hosts := hosts) (cache := cache) (trap := trap)
                      (expectedTag := UInt32.ofNat info.cidx) (thenBody := thenProg)
                      (elseBody := elseProg) (rest := outer) (frames := frames) hGetLs)
                  rw [empty] at hStepTest
                  have hCidxLt : info.cidx < 256 := by
                    unfold constructorTagFitsUInt8 at fit
                    have : UInt8.size = 256 := rfl
                    simp only [decide_eq_true_eq] at fit; omega
                  have hEqIff : (v.toUInt32 = UInt32.ofNat info.cidx) ↔ (info.cidx = v.toNat) := by
                    constructor
                    · intro h
                      have hN := congrArg UInt32.toNat h
                      have hC32 : info.cidx < UInt32.size := by
                        have : UInt32.size = 4294967296 := rfl; omega
                      rw [UInt8.toNat_toUInt32, UInt32.toNat_ofNat_of_lt' hC32] at hN
                      exact hN.symm
                    · intro h
                      rw [h, hV32]
                  by_cases hMatch : info.cidx = v.toNat
                  · simp only [List.find?, beq_iff_eq.mpr hMatch, Option.some.injEq] at hFindAlt
                    subst alt
                    simp only [
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at reachedArm
                    have hTgtThen : atTime (returnMachine cache trap target.wasmModule hosts.env)
                        initial (time + 4) =
                        .inr ⟨store, .running ls (thenProg ++ []), .label 0 [] outer :: frames⟩ := by
                      simpa [hEqIff.mpr hMatch] using hStepTest
                    have hFsThen : FrameStack tables mod entry input oracle cache trap src target hosts fn
                        initial sc.result vctx (none :: labels) sc.joins (.label 0 [] outer :: frames) ls am
                        (ImpureHygiene.codeBinders armCode) vLabels thenFl.branches :=
                      .iff (fun l hl => hBrEq ▸ List.mem_append.mpr (.inl hl))
                        (fstack.shrinkBinders hArmSub)
                    exact ih.1 (outer := []) armRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                      reachedArm traceEq worldEq globalsEq kept localKindsEq
                      altsScal.1 altsNonU8.1 hUbPair.1 hEdArm altsDefLast.1 hJdArm joinsAgree
                      hThenComp hThenEmit image scKinds empty heap descriptors ready
                      hFsThen hThenValid hTgtThen
                  · simp only [List.find?, beq_eq_false_iff_ne.mpr hMatch] at hFindAlt
                    have hNeU32 : ¬ (v.toUInt32 = UInt32.ofNat info.cidx) :=
                      fun h => hMatch (hEqIff.mp h)
                    have hTgtElse : atTime (returnMachine cache trap target.wasmModule hosts.env)
                        initial (time + 4) =
                        .inr ⟨store, .running ls (elseProg ++ []), .label 0 [] outer :: frames⟩ := by
                      simpa [hNeU32] using hStepTest
                    have hFsElse : FrameStack tables mod entry input oracle cache trap src target hosts fn
                        initial sc.result vctx (none :: labels) sc.joins (.label 0 [] outer :: frames) ls am
                        (ImpureHygiene.altsBinders rest) vLabels elseFl.branches :=
                      .iff (fun l hl => hBrEq ▸ List.mem_append.mpr (.inr hl))
                        (fstack.shrinkBinders hRestSub)
                    exact ih.2 (outer := []) moreRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                      reachedArm traceEq worldEq globalsEq kept localKindsEq
                      altsScal.2 altsNonU8.2 hUbPair.2.1 hEdRest altsDefLast.2 hJdRest joinsAgree
                      hGetDiscr (by simp [Spec.discriminator]) hFindAlt hFbRest hElseComp hElseChain
                      image scKinds empty heap descriptors ready
                      hFsElse hElseValid hTgtElse
          | uint16 v =>
              -- Impossible under validation (`getTag` requires `leanCompatible .tobject`)
              exfalso
              have hKindU16 : findLocalKind? ctx.localKinds discr = some .uint16 := by
                rw [localKindsEq]; exact scKinds.1 discr (.uint16 v) hGetDiscr
              have hMode : caseDiscriminatorMode ctx discr = .objectTag := by
                simp [caseDiscriminatorMode, hKindU16]
              have hFits64 : constructorTagFitsUInt64 info = true := by
                unfold constructorTagFitsUInt8 at fit; unfold constructorTagFitsUInt64
                have : UInt8.size = 256 := rfl
                have : UInt64.size = 18446744073709551616 := rfl
                simp only [decide_eq_true_eq] at fit ⊢; omega
              change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx discr)
                discr (.ctorAlt info armCode :: rest) fallback = .ok code at hChainComp
              rw [compileCaseChainWithM.eq_def] at hChainComp
              simp only [caseConstructorTagFits, hMode, hFits64, ↓reduceIte] at hChainComp
              obtain ⟨tC, _, hChainComp⟩ := Concrete.validator_bind_ok hChainComp
              obtain ⟨eC, _, hChainComp⟩ := Concrete.validator_bind_ok hChainComp
              simp only [pure, Except.pure, Except.ok.injEq] at hChainComp
              subst code
              have hBad := (checkInstructions_getTag_not_wide_scalar
                (by simpa [caseTagTest, caseTagEq] using hValid)).1
              change vctx.localKind? discr ≠ some .uint16 at hBad
              rw [vctxKinds discr] at hBad
              rw [← localKindsEq] at hBad
              exact hBad hKindU16
          | uint32 v =>
              -- Impossible under validation (`getTag` requires `leanCompatible .tobject`)
              exfalso
              have hKindU32 : findLocalKind? ctx.localKinds discr = some .uint32 := by
                rw [localKindsEq]; exact scKinds.1 discr (.uint32 v) hGetDiscr
              have hMode : caseDiscriminatorMode ctx discr = .objectTag := by
                simp [caseDiscriminatorMode, hKindU32]
              have hFits64 : constructorTagFitsUInt64 info = true := by
                unfold constructorTagFitsUInt8 at fit; unfold constructorTagFitsUInt64
                have : UInt8.size = 256 := rfl
                have : UInt64.size = 18446744073709551616 := rfl
                simp only [decide_eq_true_eq] at fit ⊢; omega
              change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx discr)
                discr (.ctorAlt info armCode :: rest) fallback = .ok code at hChainComp
              rw [compileCaseChainWithM.eq_def] at hChainComp
              simp only [caseConstructorTagFits, hMode, hFits64, ↓reduceIte] at hChainComp
              obtain ⟨tC, _, hChainComp⟩ := Concrete.validator_bind_ok hChainComp
              obtain ⟨eC, _, hChainComp⟩ := Concrete.validator_bind_ok hChainComp
              simp only [pure, Except.pure, Except.ok.injEq] at hChainComp
              subst code
              have hBad := (checkInstructions_getTag_not_wide_scalar
                (by simpa [caseTagTest, caseTagEq] using hValid)).2
              change vctx.localKind? discr ≠ some .uint32 at hBad
              rw [vctxKinds discr] at hBad
              rw [← localKindsEq] at hBad
              exact hBad hKindU32
      | object ref =>
          have hNotU8 : findLocalKind? ctx.localKinds discr ≠ some .uint8 := by
            rw [localKindsEq]; exact scKinds.2 discr ref hGetDiscr
          have hMode : caseDiscriminatorMode ctx discr = .objectTag := by
            unfold caseDiscriminatorMode
            cases hK : findLocalKind? ctx.localKinds discr with
            | none => rfl
            | some k =>
                cases k <;> first | rfl | exact False.elim (hNotU8 hK)
          have hFits64 : constructorTagFitsUInt64 info = true := by
            unfold constructorTagFitsUInt8 at fit; unfold constructorTagFitsUInt64
            have : UInt8.size = 256 := rfl
            have : UInt64.size = 18446744073709551616 := rfl
            simp only [decide_eq_true_eq] at fit ⊢; omega
          obtain ⟨thenProg, elseProg, discrIdx, getTagIdx, ⟨thenCode, hThenComp, hThenEmit⟩,
            hElseChain, hDiscrIdx, hGetTagIdx, rfl⟩ :=
            CaseChainAdapted.objectConstructor_eq hMode hFits64 hChain
          have hCodeForm : ∃ elseCode,
              compileCaseChain ctx discr rest fallback = .ok elseCode ∧
              code = [.localGet discr, .call (.runtime .getTag),
                .i64Const .uint64 (UInt64.ofNat info.cidx), .i64Eq,
                .ifElse thenCode elseCode] := by
            change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx discr)
              discr (.ctorAlt info armCode :: rest) fallback = .ok code at hChainComp
            rw [compileCaseChainWithM.eq_def] at hChainComp
            simp only [caseConstructorTagFits, hMode, hFits64, ↓reduceIte, hThenComp, bind, Except.bind] at hChainComp
            cases hEC : compileCaseChainWithM (compileCode ctx) .objectTag discr rest fallback with
            | error _ => simp [hEC] at hChainComp
            | ok elseCode =>
                simp only [hEC, pure, Except.pure, Except.ok.injEq] at hChainComp
                refine ⟨elseCode, ?_, by simpa [caseTagTest, caseTagEq] using hChainComp.symm⟩
                change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx discr)
                  discr rest fallback = .ok elseCode
                simpa [hMode] using hEC
          obtain ⟨elseCode, hElseComp, hCodeEq⟩ := hCodeForm
          subst hCodeEq
          obtain ⟨sIn, thenFl, elseFl, hThenValid, hElseValid, hBrEq⟩ :=
            checkInstructions_ifElse_inv
              (pre := [.localGet discr, .call (.runtime .getTag),
                .i64Const .uint64 (UInt64.ofNat info.cidx), .i64Eq])
              (fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> trivial)
              (by simpa using hValid)
          obtain ⟨cDiscr, locDiscr, relDiscr⟩ := image.reads trivial hGetDiscr
          cases cDiscr with
          | word32 a =>
              obtain ⟨idxD, foundD, physD⟩ := image.physical locDiscr
              have hIdxEq : discrIdx = idxD := Option.some.inj (hDiscrIdx.symm.trans foundD)
              subst hIdxEq
              have hGetLs : ls.get discrIdx = some (.i32 (UInt32.ofNat a.value)) := by
                simpa [ConcreteValue.toLaneValue, physicalOfLane] using physD
              have hInvoke := getTagStep_of_heapRel heap relDiscr ⟨ref, rfl⟩ hDiscr
              have hStepTest := atTime_add_of_returnMachine targetAt
                (objectTag_test_exec_frames adapted resolved hGetTagIdx hGetLs ready hInvoke)
              rw [empty] at hStepTest
              have hTagLt : tag < 2 ^ 64 := by
                cases ref with
                | tagged n bound =>
                    simp only [Spec.discriminator, Except.ok.injEq] at hDiscr
                    subst tag
                    have hMax : WordSize.bits32.maxTaggedPayload < 2 ^ 64 := by decide
                    omega
                | heap l =>
                    simp only [Spec.discriminator] at hDiscr
                    obtain ⟨c, hCtor, hEq⟩ := Spec.bind_ok hDiscr
                    cases hEq
                    unfold Spec.ctorAt at hCtor
                    obtain ⟨l', hLoc, hCtor⟩ := Spec.bind_ok hCtor
                    simp only [Spec.need, Spec.Value.loc?, Except.ok.injEq] at hLoc
                    subst l'
                    obtain ⟨cell, hLive, hCtor⟩ := Spec.bind_ok hCtor
                    obtain ⟨atCell, alive⟩ := spec_live_iff.mp hLive
                    cases hObj : cell.object with
                    | ctor k =>
                        rw [hObj] at hCtor; cases hCtor
                        cases relDiscr with
                        | heap _ _ map _ =>
                            obtain ⟨hdr, _, _, _, hBody⟩ := heap.at_live atCell alive map
                            simp only [ObjectRel, hObj] at hBody
                            obtain ⟨hdr2, _, _, _, _, hAux0, _, _, _, _⟩ := hBody.header
                            have hLt32 : hdr2.aux0.toNat < 2 ^ 32 := hdr2.aux0.toNat_lt
                            omega
                    | _ => rw [hObj] at hCtor; simp [throw, throwThe, MonadExceptOf.throw] at hCtor
              have hCidxLt : info.cidx < 2 ^ 64 := by
                unfold constructorTagFitsUInt8 at fit
                have : UInt8.size = 256 := rfl
                simp only [decide_eq_true_eq] at fit; omega
              have hEqIff : (UInt64.ofNat tag = UInt64.ofNat info.cidx) ↔ (info.cidx = tag) := by
                constructor
                · intro h
                  have hN := congrArg UInt64.toNat h
                  have hS : UInt64.size = 2 ^ 64 := rfl
                  rw [UInt64.toNat_ofNat_of_lt' (by omega : tag < UInt64.size),
                    UInt64.toNat_ofNat_of_lt' (by omega : info.cidx < UInt64.size)] at hN
                  exact hN.symm
                · intro h; rw [h]
              by_cases hMatch : info.cidx = tag
              · simp only [List.find?, beq_iff_eq.mpr hMatch, Option.some.injEq] at hFindAlt
                subst alt
                simp only [
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default] at reachedArm
                have hTgtThen : atTime (returnMachine cache trap target.wasmModule hosts.env)
                    initial (time + 5) =
                    .inr ⟨store, .running ls (thenProg ++ []), .label 0 [] outer :: frames⟩ := by
                  simpa [hEqIff.mpr hMatch] using hStepTest
                have hFsThen : FrameStack tables mod entry input oracle cache trap src target hosts fn
                    initial sc.result vctx (none :: labels) sc.joins (.label 0 [] outer :: frames) ls am
                    (ImpureHygiene.codeBinders armCode) vLabels thenFl.branches :=
                  .iff (fun l hl => hBrEq ▸ List.mem_append.mpr (.inl hl))
                    (fstack.shrinkBinders hArmSub)
                exact ih.1 (outer := []) armRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                  reachedArm traceEq worldEq globalsEq kept localKindsEq
                  altsScal.1 altsNonU8.1 hUbPair.1 hEdArm altsDefLast.1 hJdArm joinsAgree
                  hThenComp hThenEmit image scKinds empty heap descriptors ready
                  hFsThen hThenValid hTgtThen
              · simp only [List.find?, beq_eq_false_iff_ne.mpr hMatch] at hFindAlt
                have hNeU64 : ¬ (UInt64.ofNat tag = UInt64.ofNat info.cidx) :=
                  fun h => hMatch (hEqIff.mp h)
                have hTgtElse : atTime (returnMachine cache trap target.wasmModule hosts.env)
                    initial (time + 5) =
                    .inr ⟨store, .running ls (elseProg ++ []), .label 0 [] outer :: frames⟩ := by
                  simpa [hNeU64] using hStepTest
                have hFsElse : FrameStack tables mod entry input oracle cache trap src target hosts fn
                    initial sc.result vctx (none :: labels) sc.joins (.label 0 [] outer :: frames) ls am
                    (ImpureHygiene.altsBinders rest) vLabels elseFl.branches :=
                  .iff (fun l hl => hBrEq ▸ List.mem_append.mpr (.inr hl))
                    (fstack.shrinkBinders hRestSub)
                exact ih.2 (outer := []) moreRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf; try omega) hSz))
                  reachedArm traceEq worldEq globalsEq kept localKindsEq
                  altsScal.2 altsNonU8.2 hUbPair.2.1 hEdRest altsDefLast.2 hJdRest joinsAgree
                  hGetDiscr hDiscr hFindAlt hFbRest hElseComp hElseChain
                  image scKinds empty heap descriptors ready
                  hFsElse hElseValid hTgtElse
          | word64 _ => cases relDiscr
          | float32 _ => cases relDiscr
          | float64 _ => cases relDiscr }

/-- Execute any `ResetReuseBody` on the concrete hosted machine from any matched
state with an arbitrary enclosing `FrameStack`. -/
theorem ResetReuseBody.run_or_exhaust
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {body : Spec.Code} {b n time : Nat}
    {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {src : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {program outer : Wasm.Program}
    {frames : List StructuredWasmFrame} {store : Wasm.Store Host}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {vctx : Fir.Wasm.CheckContext} {vLabels : List Fir.Wasm.LabelTarget}
    {sValid : Fir.Wasm.OperandStack} {flValid : Fir.Wasm.Flow}
    (chain : ResetReuseBody body b)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (safe : NoLocalFault mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩)
    (traceEq : rt.trace = input.rt.trace) (worldEq : rt.world = input.rt.world)
    (globalsEq : rt.globals = input.rt.globals)
    (kept : KeepsResult sc)
    (localKindsEq : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    (vctxKinds : ∀ x, vctx.localKind? x = findLocalKind? (fn.params.toList ++ fn.locals.toList) x)
    (bodyScal : BodyScalarKindsAligned (fn.params.toList ++ fn.locals.toList) body)
    (bodyNonU8 : BodyNonUInt8Aligned (fn.params.toList ++ fn.locals.toList) body)
    (uniqueBinders : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders body))
    (envDisj : EnvDisjoint sc.env (ImpureHygiene.codeBinders body))
    (bodyDefLast : BodyDefaultLast body)
    (joinsDisj : JoinsDisjoint sc.joins (ImpureHygiene.codeBinders body))
    (joinsAgree : ∀ j jc, sc.joins.lookup j = some jc → findJoinPoint? ctx.joins j = some jc.decl)
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn labels code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (scKinds : ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) sc)
    (empty : ls.values = [])
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (descriptors : store.host.closureDescriptors = tables.descriptors)
    (ready : clearFailure store = store)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (fstack : FrameStack tables mod entry input oracle cache trap src target hosts fn
      initial sc.result vctx labels sc.joins frames ls am
      (ImpureHygiene.codeBinders body) vLabels flValid.branches)
    (hValid : Fir.Wasm.checkInstructions { vctx with labels := vLabels } (some sValid) code = .ok flValid)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), frames⟩) :
    RunOutcome tables mod entry input oracle cache trap target hosts initial rt store am :=
  (run_or_exhaust_aux accepted admissible entryArgs owned safe vctxKinds adapted resolved
      (sizeOf body)).1
    chain (Nat.le_refl _) sourceAt traceEq worldEq globalsEq kept localKindsEq bodyScal bodyNonU8
    uniqueBinders envDisj bodyDefLast joinsDisj joinsAgree compiled emitted image scKinds empty
    heap descriptors ready fstack hValid targetAt

/-! ## Section 4: Oracle independence and `SmallRun` transport for `ResetReuseBody` -/

/-- Closure invariant on a dynamic join stack: every captured join body lies in
`ResetReuseBody`, and its own captured join stack is recursively `JoinClosed`. -/
inductive JoinClosed : List (FVarId × Spec.Join .bits32) → Prop where
  | nil : JoinClosed []
  | cons {j : FVarId} {jc : Spec.Join .bits32} {rest : List (FVarId × Spec.Join .bits32)} {b : Nat}
      (body : ResetReuseBody jc.decl.value b)
      (inner : JoinClosed jc.joins)
      (tail : JoinClosed rest) :
      JoinClosed ((j, jc) :: rest)

theorem JoinClosed.lookup {joins : List (FVarId × Spec.Join .bits32)} {j : FVarId}
    {jc : Spec.Join .bits32}
    (h : JoinClosed joins) (lk : joins.lookup j = some jc) :
    (∃ b, ResetReuseBody jc.decl.value b) ∧ JoinClosed jc.joins := by
  induction h with
  | nil => simp at lk
  | @cons j' jc' rest' b' body inner _ _ ihTail =>
      simp only [List.lookup] at lk
      cases hEq : (j == j') with
      | true => rw [hEq] at lk; cases lk; exact ⟨⟨_, body⟩, inner⟩
      | false => rw [hEq] at lk; exact ihTail lk

private theorem resetReuseAlts_mem {alts : List (LCNF.Alt .impure)} {b : Nat}
    {alt : LCNF.Alt .impure}
    (ok : ResetReuseAlts alts b) (mem : alt ∈ alts) :
    ∃ b', ResetReuseBody alt.getCode b' := by
  match ok with
  | .nil => cases mem
  | .ctor _ _ arm more =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp only [
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]; exact ⟨_, arm⟩
      · exact resetReuseAlts_mem more h
  | .default arm more =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp only [
        Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]; exact ⟨_, arm⟩
      · exact resetReuseAlts_mem more h

private theorem resetReuse_step_next {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {code : Spec.Code} {b : Nat} {rt : Spec.Runtime .bits32}
    {next : Spec.State .bits32}
    (hc : ResetReuseBody code b) (hj : JoinClosed sc.joins)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc code, [], rt⟩ = .inr next) :
    (∃ v, next = ⟨.ret v, [], rt⟩) ∨
    (∃ sc' c' b' rt', next = ⟨.code sc' c', [], rt'⟩ ∧ ResetReuseBody c' b' ∧ JoinClosed sc'.joins) := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc code, [], rt⟩ = .ok (.inr next) := by
    unfold Spec.step at step; split at step <;> cases step; assumption
  cases hc with
  | done x => exact .inl (step_return_next step)
  | literal rhs _ rest =>
      right
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      unfold Spec.evalLet at run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      rw [rhs] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Spec.bind_ok run
      unfold Spec.continueLet at run
      obtain ⟨v, _, hEq⟩ := Spec.bind_ok run; cases hEq
      exact ⟨_, _, _, _, rfl, rest, hj⟩
  | enumCtor rhs tag _ _ rest =>
      right
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      unfold Spec.evalLet at run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      rw [rhs] at run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      simp only [tag, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      obtain ⟨⟨_, _⟩, _, run⟩ := Spec.bind_ok run
      unfold Spec.continueLet at run
      obtain ⟨v, _, hEq⟩ := Spec.bind_ok run; cases hEq
      exact ⟨_, _, _, _, rfl, rest, hj⟩
  | refCtor rhs ref rest =>
      right
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      unfold Spec.evalLet at run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      rw [rhs] at run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      simp only [ref, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      obtain ⟨⟨_, _⟩, _, run⟩ := Spec.bind_ok run
      unfold Spec.continueLet at run
      obtain ⟨v, _, hEq⟩ := Spec.bind_ok run; cases hEq
      exact ⟨_, _, _, _, rfl, rest, hj⟩
  | @read d tail _ kind rest =>
      right
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      unfold Spec.evalLet at run
      obtain ⟨tD, _, run⟩ := Spec.bind_ok run
      have hCont : ∀ {h1 : Spec.Heap .bits32} {v1 : Spec.Value .bits32},
          Spec.continueLet (Spec.State.mk (.code sc (.let d tail)) [] { rt with heap := h1 })
            sc d.fvarId tD tail v1 = .ok next →
          ∃ sc' c' b' rt', next = ⟨.code sc' c', [], rt'⟩ ∧ ResetReuseBody c' b' ∧ JoinClosed sc'.joins := by
        intro h1 v1 hC
        unfold Spec.continueLet at hC
        obtain ⟨_, _, hEq⟩ := Spec.bind_ok hC
        have hEq' : next = Spec.State.mk (.code (Spec.boundScope sc d.fvarId _) tail) [] { rt with heap := h1 } :=
          (Except.ok.inj hEq).symm
        exact ⟨_, _, _, _, hEq', rest, hj⟩
      cases kind with
      | object _ _ rhs _ =>
          rw [rhs] at run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          exact hCont run
      | usize _ _ rhs =>
          rw [rhs] at run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          exact hCont run
      | scalar _ _ _ rhs _ =>
          rw [rhs] at run
          cases tD with
          | scalar _ =>
              obtain ⟨_, _, run⟩ := Spec.bind_ok run
              obtain ⟨_, _, run⟩ := Spec.bind_ok run
              obtain ⟨_, _, run⟩ := Spec.bind_ok run
              exact hCont run
          | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at run
      | unbox _ rhs _ =>
          rw [rhs] at run
          cases tD with
          | scalar _ =>
              obtain ⟨_, _, run⟩ := Spec.bind_ok run
              obtain ⟨_, _, run⟩ := Spec.bind_ok run
              exact hCont run
          | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at run
      | shared _ rhs =>
          rw [rhs] at run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          exact hCont run
  | inc rest =>
      right
      obtain ⟨_, _, _, nextEq⟩ := source_inc_step' rfl step
      exact ⟨_, _, _, _, nextEq, rest, hj⟩
  | dec rest =>
      right
      obtain ⟨_, _, _, _, nextEq⟩ := source_dec_step rfl step
      exact ⟨_, _, _, _, nextEq, rest, hj⟩
  | persistent skip rest =>
      right
      cases skip with
      | inc _ _ _ =>
          simp only [Spec.advance, Spec.runCode] at run
          obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at run
          exact ⟨_, _, _, _, run.symm, rest, hj⟩
      | dec _ _ _ _ =>
          simp only [Spec.advance, Spec.runCode] at run
          obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
          obtain ⟨_, _, run⟩ := Spec.bind_ok run
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at run
          exact ⟨_, _, _, _, run.symm, rest, hj⟩
  | oset rest =>
      right
      obtain ⟨_, _, _, _, _, _, nextEq⟩ := source_oset_step rfl step
      exact ⟨_, _, _, _, nextEq, rest, hj⟩
  | uset rest =>
      right
      obtain ⟨_, _, _, _, _, nextEq⟩ := source_uset_step rfl step
      exact ⟨_, _, _, _, nextEq, rest, hj⟩
  | sset rest =>
      right
      obtain ⟨_, _, _, _, _, _, nextEq⟩ := source_sset_step rfl step
      exact ⟨_, _, _, _, nextEq, rest, hj⟩
  | setTag rest =>
      right
      obtain ⟨_, _, _, _, nextEq⟩ := source_setTag_step rfl step
      exact ⟨_, _, _, _, nextEq, rest, hj⟩
  | del rest =>
      right
      obtain ⟨_, _, _, _, nextEq⟩ := source_del_step rfl step
      exact ⟨_, _, _, _, nextEq, rest, hj⟩
  | @casesUInt8 cs _ altsOk =>
      right
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      obtain ⟨tagN, _, run⟩ := Spec.bind_ok run
      obtain ⟨alt, hFind, run⟩ := Spec.bind_ok run
      have hMem : alt ∈ cs.alts.toList := by
        unfold Spec.need at hFind
        split at hFind
        · rename_i hF
          cases hFind
          exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hF)
        · cases hFind
      obtain ⟨b', hArm⟩ := resetReuseAlts_mem altsOk hMem
      cases alt with
      | default _ => cases run; exact ⟨_, _, _, _, rfl, hArm, hj⟩
      | alt _ _ _ h => nomatch h
      | ctorAlt info _ =>
          obtain ⟨_, _, hR⟩ := Spec.bind_ok run; cases hR; exact ⟨_, _, _, _, rfl, hArm, hj⟩
  | jp _ bodyRR contRR =>
      right
      simp only [Spec.advance, Spec.runCode, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Sum.inr.injEq] at run
      subst next
      exact ⟨_, _, _, _, rfl, contRR, .cons bodyRR hj hj⟩
  | jmp j args =>
      right
      simp only [Spec.advance, Spec.runCode] at run
      obtain ⟨_, run, done⟩ := Spec.bind_ok run; cases done
      obtain ⟨jc, hNeed, run⟩ := Spec.bind_ok run
      have hLk : sc.joins.lookup j = some jc := by
        unfold Spec.need at hNeed; split at hNeed <;> cases hNeed; assumption
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      obtain ⟨_, _, run⟩ := Spec.bind_ok run
      cases run
      obtain ⟨⟨b', hBody⟩, hInner⟩ := hj.lookup hLk
      exact ⟨_, _, _, _, rfl, hBody, hInner⟩

private theorem resetReuse_noCalls
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code} {b : Nat}
    {oracle : Spec.ExternalOracle .bits32} {input : SourceInput}
    (chain : ResetReuseBody body b)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList) :
    ∀ k st, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) k = .inr st →
    (k = 0 ∨ k = 1 ∨
      (∃ sc c b' rt', st = ⟨.code sc c, [], rt'⟩ ∧ ResetReuseBody c b' ∧ JoinClosed sc.joins) ∨
      (∃ v rt', st = ⟨.ret v, [], rt'⟩)) := by
  intro k
  induction k with
  | zero => intro _ _; exact .inl rfl
  | succ k ih =>
      intro st hAt
      match k with
      | 0 => exact .inr (.inl rfl)
      | 1 =>
          obtain ⟨_, _, hAt2⟩ := regular_start (oracle := oracle) accepted found regular isCode inputs
          rw [hAt2] at hAt; cases hAt
          exact .inr (.inr (.inl ⟨_, body, b, input.rt, rfl, chain, .nil⟩))
      | m + 2 =>
          rw [Spec.atTime] at hAt
          cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (m + 2) with
          | inl _ => rw [hPrev] at hAt; cases hAt
          | inr prev =>
              rw [hPrev] at hAt
              rcases ih prev hPrev with h0 | h1 | ⟨sc, c, b', rt', rfl, hc, hj⟩ | ⟨v, rt', rfl⟩
              · omega
              · omega
              · rcases resetReuse_step_next hc hj hAt with ⟨v, rfl⟩ | ⟨sc', c', b'', rt'', rfl, hc', hj'⟩
                · exact .inr (.inr (.inr ⟨v, rt', rfl⟩))
                · exact .inr (.inr (.inl ⟨sc', c', b'', rt'', rfl, hc', hj'⟩))
              · obtain ⟨bStop, hStop⟩ := step_ret_nil_stops (mod := mod)
                  (policy := Spec.stickyRcPolicy .bits32) (oracle := oracle) (v := v) (rt := rt')
                dsimp only at hAt
                rw [hStop] at hAt; cases hAt

private theorem atTime_oracle_indep_of_resetReuse
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
    {o₁ o₂ : Spec.ExternalOracle .bits32} {input : SourceInput}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (k : Nat) (st : Spec.State .bits32)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
      (Spec.start mod entry input.args input.rt) k = .inr st)
    (noCalls : ∀ j, j < k → ∀ s,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
        (Spec.start mod entry input.args input.rt) j = .inr s →
      (j = 0 ∨ j = 1 ∨ ∃ sc c, s.control = .code sc c)) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂
      (Spec.start mod entry input.args input.rt) k = .inr st := by
  induction k generalizing st with
  | zero => exact reached
  | succ k ih =>
      rw [Spec.atTime] at reached ⊢
      cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
          (Spec.start mod entry input.args input.rt) k with
      | inl _ => rw [hPrev] at reached; cases reached
      | inr prev =>
          rw [hPrev] at reached
          dsimp only at reached
          have hPrev2 := ih prev hPrev (fun j hj => noCalls j (Nat.lt_succ_of_lt hj))
          rw [hPrev2]
          dsimp only
          rcases noCalls k (Nat.lt_succ_self k) prev hPrev with rfl | rfl | ⟨sc, c, hCtrl⟩
          · have hInit := accepted.start.2
            cases hPrev
            simpa [Spec.start, hInit, Spec.step, Spec.advance] using reached
          · have hInit := accepted.start.2
            have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
                (Spec.start mod entry input.args input.rt) 1 =
                .inr ⟨.call entry input.args, [], input.rt⟩ := by
              simp [Spec.atTime, Spec.start, hInit, Spec.step, Spec.advance, Spec.initNext,
                bind, Except.bind, pure, Except.pure]
            rw [hAt1] at hPrev
            cases hPrev
            have sameInvoke :
                Spec.invoke mod o₁ ⟨.call entry input.args, [], input.rt⟩ entry input.args =
                Spec.invoke mod o₂ ⟨.call entry input.args, [], input.rt⟩ entry input.args := by
              simp [Spec.invoke, found, regular, isCode, Spec.need, bind, Except.bind]
            unfold Spec.step Spec.advance at reached ⊢
            dsimp only at reached ⊢
            rw [sameInvoke] at reached
            exact reached
          · cases prev with
            | mk ctrl fr rt =>
                dsimp only at hCtrl
                subst ctrl
                rw [← step_oracle_indep_code (o₁ := o₁) (o₂ := o₂)]
                exact reached

/-- Transport a `SmallRun` heap bound across external oracles for any
call-free `ResetReuseBody`. -/
theorem smallRun_transport_resetReuse
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code} {b : Nat}
    {o₁ o₂ : Spec.ExternalOracle .bits32} {input : SourceInput}
    (chain : ResetReuseBody body b)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList)
    (small : SmallRun mod o₂ entry input) :
    ∀ k s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
      (Spec.start mod entry input.args input.rt) k = .inr s →
      heapBytes s.rt.heap ≤ floorBytes := by
  intro k s hAtK
  have hAtK2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₂
      (Spec.start mod entry input.args input.rt) k = .inr s := by
    apply atTime_oracle_indep_of_resetReuse (body := body) accepted found regular isCode k s hAtK
    intro j hj s' hAtJ
    rcases resetReuse_noCalls chain accepted found regular isCode inputs j s' hAtJ with
      rfl | rfl | ⟨sc, c, _, _, rfl, _, _⟩ | ⟨v, rt', rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨sc, c, rfl⟩)
    · obtain ⟨bStop, hStopStep⟩ := step_ret_nil_stops (mod := mod)
        (policy := Spec.stickyRcPolicy .bits32) (oracle := o₁) (v := v) (rt := rt')
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) o₁
          (Spec.start mod entry input.args input.rt) (j + 1) = .inl bStop := by
        rw [Spec.atTime, hAtJ]; exact hStopStep
      have hStop := spec_stopped hAtNext hj
      rw [hAtK] at hStop; cases hStop
  exact small.heap hAtK2

end FirTalos.HostedSteps
