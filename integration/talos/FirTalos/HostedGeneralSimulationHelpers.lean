module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedDirectCallContract
public import FirTalos.HostedBoxes
public import FirTalos.HostedUpdateSteps
public import FirTalos.HostedMemRel
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedReads
import all FirTalos.HostedEntry
import all FirTalos.HostedReadResolver
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedUpdateSteps
import all FirTalos.HostedAllocation
import all FirTalos.HostedConstructors
import all FirTalos.HostedDirectCallContract
import Fir.LeanIR.CoreBodies

/-!
# Hosted Wave 5: General Hosted Simulation Helpers

Reusable, label-aware symbolic validation, persistence, execution, and join-point
helpers powering `HostedGeneralSimulation.lean`:
1. `fnCheckContextWithLabels`: symbolic validation under active `.block`/`.br`
   label stacks, preserving branch-target sets across every instruction step.
2. `PersistentPreserved` lemmas for constructor updates (`modifyCtor`), shallow
   deletion (`specDel`), and scalar boxing (`Payload.box`).
3. `box_step_exec_frames`: 3-step success or 1-step genuine `ValidCut` heap
   exhaustion for `.box`, reusing `Fir.Compiler.HeapBoxes` and `Payload`.
4. `erased_step_exec_frames`: 2-step execution for `.let d (.erased)`.
5. `oset_step_exec_frames`, `uset_step_exec_frames`, `sset_step_exec_frames`,
   `setTag_step_exec_frames`, `del_step_exec_frames`: unconditional multi-frame
   execution of constructor updates and shallow deletion on `returnMachine`,
   reusing `HostedUpdateSteps` directly.
6. `jp_step_exec` & `jmp_step_exec`: direct proof of `.jp` (`.block` entry) and
   `.jmp` (`compileJump` argument evaluation, reverse `.localSet`s, and `.br`
   label-stack unwinding) on `returnMachine`.
7. `cases_step_exec_general` & `directCall_enter_general`: context- and
   label-generalized `.cases` and internal direct `.fap` step execution.
8. Trace-general source-run world and prefix lemmas supporting non-empty public
   traces from future external-call plugins.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation
open private Elided.lower from FirTalos.HostedContinuation
open private return_source return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private bind_success argument_slot from FirTalos.HostedEntry
open private validator_bind_ok from FirTalos.HostedReadResolver
open private persistentPreserved_refl persistentPreserved_trans persistentPreserved_alloc
  persistentPreserved_retains persistentPreserved_release
  persistentPreserved_setIfInBounds_of_nonPersistent genuineCaches_of_persistentPreserved NoFail
  noFail_pure noFail_bind noFail_need noFail_ensure noFail_live noFail_ctorAt noFail_checkedValue
  noFail_continueLet noFail_scopeArg noFail_arrayMapM noFail_tag noFail_scalarRead noFail_unbox
  noFail_releaseAt spec_stopped
  from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)
open private source_oset_step source_uset_step source_sset_step source_setTag_step
  source_del_step heapObj_word32_of_modifyCtor ctor_write_sizes exec_binary_void_call
  from FirTalos.HostedUpdateSteps
open Fir.LeanIR.Spec.RC (bindList bind_eq)
open private classified alloc_return from FirTalos.HostedAllocation
open FirTalos.HostedSteps (failedStore)
open private load_constructor from FirTalos.HostedConstructors
open private check_let_tail_dc' check_inc_tail_dc' check_dec_tail_dc'
  check_cases_normalized_and_alts normalized_default_tail normalized_cons_ctor
  from FirTalos.HostedDirectCallContract

/-! ## 1. Label-aware symbolic validation (`fnCheckContextWithLabels`) -/

/-- Exact symbolic validation context for one function with an active `.block`
label stack (`checkLabels`). -/
def fnCheckContextWithLabels (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (checkLabels : List Fir.Wasm.LabelTarget) : Fir.Wasm.CheckContext :=
  { fnCheckContext source fn with labels := checkLabels }

@[simp] theorem fnCheckContextWithLabels_nil (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function) :
    fnCheckContextWithLabels source fn [] = fnCheckContext source fn := rfl

theorem fnCheckContextWithLabels_localKind?_eq {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {checkLabels : List Fir.Wasm.LabelTarget}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (x : FVarId) :
    (fnCheckContextWithLabels source fn checkLabels).localKind? x =
      findLocalKind? (fn.params.toList ++ fn.locals.toList) x :=
  fnCheckContext_localKind?_eq (source := source) hNodup x

theorem fnCheckContextWithLabels_callSignature?_decl {source : Fir.Wasm.Module}
    {callerFn calleeFn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {name : Name}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    (hNoImport : findImportTarget? source (.declaration name) = none)
    (hMem : calleeFn ∈ source.functions)
    (hName : calleeFn.name = name) :
    (fnCheckContextWithLabels source callerFn checkLabels).callSignature? (.declaration name) =
      some calleeFn.signature :=
  fnCheckContext_callSignature?_decl (callerFn := callerFn) hValid hNoImport hMem hName

theorem checkInstructions_runtimeCall_sig_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {op : RuntimeOp} {s : OperandStack} {f : Flow}
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
      [.call (.runtime op)] = .ok f) :
    (fnCheckContextWithLabels source fn checkLabels).callSignature? (.runtime op) =
      some op.signature := by
  obtain ⟨f1, _, hF1, _, _⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorCall] at hF1
  cases hSig : (fnCheckContextWithLabels source fn checkLabels).callSignature? (.runtime op) with
  | none => simp [hSig] at hF1
  | some sig =>
      simp only [fnCheckContextWithLabels, fnCheckContext, validationContext,
        CheckContext.callSignature?, CheckIndex.callSignature?] at hSig ⊢
      split at hSig <;> simp_all

theorem checkInstructions_call_exact_result_labels {ctx : CheckContext} {target : CallTarget}
    {s : OperandStack} {f : Flow} {sig : Signature} {kRes : AbiKind}
    (hSig : ctx.callSignature? target = some sig) (hRes : sig.results = #[kRes])
    (hOk : checkInstructions ctx (some s) [.call target] = .ok f) :
    f.fallthrough = some (s.take (s.length - sig.params.size) ++ [kRes]) ∧ f.branches = [] := by
  obtain ⟨f1, f2, hF1, hF2, rfl⟩ := checkInstructions_cons_ok hOk
  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hF2; subst f2
  rw [symbolicValidatorCall, hSig] at hF1
  cases hPop : popKinds ctx.function.name s sig.params.toList with
  | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hF1
  | ok rem =>
      have hRemEq : rem = s.take (s.length - sig.params.size) := by
        unfold popKinds at hPop
        by_cases hLt : s.length < sig.params.size
        · simp [hLt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hPop
        · simp only [Array.length_toList, hLt, ↓reduceIte] at hPop
          split at hPop
          · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
          · simp [throw, throwThe, MonadExceptOf.throw] at hPop
      simp only [hPop, hRes, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map, Except.ok.injEq] at hF1
      subst f1
      exact ⟨by simp [hRemEq], rfl⟩

/-- Generalized `let`-continuation symbolic validation under arbitrary `checkLabels`,
also preserving branch-target membership (`flow'.branches ⊆ flow.branches`). -/
theorem checkInstructions_let_rest_kind_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {y : FVarId} {valCode restCode : List Instruction} {flow : Flow}
    {P : AbiKind → Prop}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hVal : ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s) valCode = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ P k)
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      (valCode ++ [.localSet y] ++ restCode) = .ok flow) :
    ∃ k ky flow', P k ∧
      findLocalKind? (fn.params.toList ++ fn.locals.toList) y = some ky ∧
      k.leanCompatible ky = true ∧
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) restCode = .ok flow' ∧
      (∀ l ∈ flow'.branches, l ∈ flow.branches) := by
  let ctx := fnCheckContextWithLabels source fn checkLabels
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  rw [checkInstructions_append] at hOk
  obtain ⟨fPre, hFPre, hOk⟩ := bind_success hOk
  obtain ⟨fRest, hFRest, hFlowEq⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hFlowEq
  rw [checkInstructions_append] at hFPre
  obtain ⟨fVal, hFVal, hFPre⟩ := bind_success hFPre
  obtain ⟨fSet, hFSet, hPreEq⟩ := bind_success hFPre
  simp only [pure, Except.pure, Except.ok.injEq] at hPreEq
  obtain ⟨k, hFall, hPk⟩ := hVal [] fVal hFVal
  rw [hFall] at hFSet
  obtain ⟨f1, f2, h1, h2, rfl⟩ := checkInstructions_cons_ok hFSet
  rw [symbolicValidatorLocalSet] at h1
  cases hLk : ctx.localKind? y with
  | none => simp [hLk] at h1
  | some ky =>
      simp only [hLk, List.nil_append] at h1
      cases hPop : popKinds ctx.function.name [k] [ky] with
      | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at h1
      | ok rem =>
          have hCompatAndRem : k.leanCompatible ky = true ∧ rem = [] := by
            unfold popKinds at hPop
            simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
              List.take_zero, List.drop_zero] at hPop
            by_cases hM : stackMatches [k] [ky] = true
            · simp only [hM, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPop
              exact ⟨by simpa [stackMatches] using hM, hPop.symm⟩
            · simp [hM, throw, throwThe, MonadExceptOf.throw] at hPop
          obtain ⟨hCompat, rfl⟩ := hCompatAndRem
          simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map, Except.ok.injEq] at h1
          subst f1
          simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at h2
          subst f2
          have hPreFall : fPre.fallthrough = some [] := by rw [← hPreEq]
          rw [hPreFall] at hFRest
          have hFindY : findLocalKind? (fn.params.toList ++ fn.locals.toList) y = some ky := by
            rw [← fnCheckContextWithLabels_localKind?_eq hNodup]; exact hLk
          refine ⟨k, ky, fRest, hPk, hFindY, hCompat, hFRest, fun l hl => ?_⟩
          rw [← hFlowEq]; exact List.mem_append_right _ hl

theorem checkInstructions_unary_runtime_push_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {x : FVarId} {op : RuntimeOp} {kRes p : AbiKind}
    (hSig : op.signature = { params := #[p], results := #[kRes] }) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
        [.localGet x, .call (.runtime op)] = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = kRes := by
  intro s f hOk
  obtain ⟨f1, ft1, hF1, hT1, rfl⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : (fnCheckContextWithLabels source fn checkLabels).localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1; subst f1
      simp only [Option.map] at hT1
      have hCallSig := checkInstructions_runtimeCall_sig_labels (s := s ++ [kx]) hT1
      have hFall := (checkInstructions_call_exact_result_labels hCallSig (kRes := kRes)
        (by simp [hSig]) hT1).1
      rw [hSig] at hFall
      have hTake : (s ++ [kx]).take ((s ++ [kx]).length - 1) = s := by simp
      exact ⟨kRes, by simpa [hTake] using hFall, rfl⟩

theorem checkInstructions_erased_push_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget} :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
        [.i32Const .erased 0] = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = .erased := by
  intro s f hOk
  obtain ⟨f1, f2, hF1, hF2, rfl⟩ := checkInstructions_cons_ok hOk
  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hF2; subst f2
  have hVT : (AbiKind.erased.valueType == ValueType.i32) = true := rfl
  simp only [checkInstruction, hVT, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF1
  subst f1
  exact ⟨.erased, rfl, rfl⟩

theorem checkInstructions_literal_push_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {lit : LCNF.LitValue} {k : AbiKind} (scalar : ¬∃ p, RuntimeLiteral lit p) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
        (compileLiteral k lit) = .ok f →
      ∃ k', f.fallthrough = some (s ++ [k']) ∧
        (match lit with
         | .uint8 _ => k' = .uint8
         | .uint16 _ => k' = .uint16
         | .uint32 _ => k' = .uint32
         | .uint64 _ => k' = .uint64
         | .usize _ => k' = .usize
         | _ => False) := by
  intro s f hOk
  cases lit with
  | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
  | str s' => exact False.elim (scalar ⟨_, .str s'⟩)
  | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
      simp only [compileLiteral] at hOk
      obtain ⟨f1, f2, hF1, hF2, rfl⟩ := checkInstructions_cons_ok hOk
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hF2; subst f2
      simp only [checkInstruction, AbiKind.valueType,
        show (ValueType.i32 == ValueType.i32) = true from rfl,
        show (ValueType.i64 == ValueType.i64) = true from rfl,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF1
      subst f1
      exact ⟨_, rfl, rfl⟩

theorem checkInstructions_allocCtor_push_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {kinds : Array AbiKind} {result : AbiKind}
    (hSz : kinds.size = raw.size) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
        ((raw.map operand).toList ++ [.call (.runtime (.allocCtor info kinds result))]) = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = result := by
  intro s f hOk
  have hOpArgs : ∀ i ∈ (raw.map operand).toList, DeclArgInst i := by
    intro i hi
    rw [Array.toList_map] at hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    cases a with
    | erased => exact .erased
    | fvar y => exact .localGet y
    | type _ h => nomatch h
  rw [checkInstructions_append] at hOk
  obtain ⟨fArgs, hFArgs, hOk⟩ := bind_success hOk
  obtain ⟨fCall, hFCall, hEq⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hEq
  obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_declArgs_push hOpArgs s fArgs hFArgs
  rw [hFallArgs] at hFCall
  have hCallSig := checkInstructions_runtimeCall_sig_labels hFCall
  have hFall := (checkInstructions_call_exact_result_labels hCallSig (kRes := result)
    (by rfl) hFCall).1
  have hLenEq : ks.length = kinds.size := by simpa [hSz] using hLenKs
  refine ⟨result, ?_, rfl⟩
  rw [← hEq]
  simpa [RuntimeOp.signature, List.length_append, hLenEq, Nat.add_sub_cancel, List.take_left] using hFall

theorem checkInstructions_unary_void_rest_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {x : FVarId} {op : RuntimeOp} {p1 : AbiKind} {rest : List Instruction} {flow : Flow}
    (hOpSig : op.signature = { params := #[p1], results := #[] })
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      (.localGet x :: .call (.runtime op) :: rest) = .ok flow) :
    ∃ flow',
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) rest = .ok flow' ∧
      (∀ l ∈ flow'.branches, l ∈ flow.branches) := by
  let ctx := fnCheckContextWithLabels source fn checkLabels
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  obtain ⟨f1, fTail1, hF1, hTail1, hEq1⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : ctx.localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1; subst f1
      obtain ⟨f2, fRest, hF2, hFRest, hEq2⟩ := checkInstructions_cons_ok hTail1
      rw [symbolicValidatorCall] at hF2
      cases hSig : ctx.callSignature? (.runtime op) with
      | none => simp [hSig] at hF2
      | some sig =>
          have hSigEq : sig = op.signature := by
            simp only [ctx, fnCheckContextWithLabels, fnCheckContext, validationContext,
              CheckContext.callSignature?, CheckIndex.callSignature?] at hSig
            split at hSig <;> simp_all
          subst sig
          rw [hSig, hOpSig] at hF2
          simp only [Option.map, List.nil_append] at hF2
          cases hPop : popKinds ctx.function.name [kx] [p1] with
          | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hF2
          | ok rem =>
              have hRem : rem = [] := by
                unfold popKinds at hPop
                simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
                  List.take_zero] at hPop
                split at hPop
                · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
                · simp [throw, throwThe, MonadExceptOf.throw] at hPop
              subst rem
              simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
                Functor.map, Except.map, Except.ok.injEq] at hF2
              subst f2
              refine ⟨fRest, by simpa using hFRest, fun l hl => ?_⟩
              rw [hEq1, hEq2]
              exact List.mem_append_right _ (List.mem_append_right _ hl)

theorem checkInstructions_binary_void_rest_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {x : FVarId} {second : Instruction} {op : RuntimeOp} {p1 p2 : AbiKind}
    {rest : List Instruction} {flow : Flow}
    (hSecond : DeclArgInst second)
    (hOpSig : op.signature = { params := #[p1, p2], results := #[] })
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      (.localGet x :: second :: .call (.runtime op) :: rest) = .ok flow) :
    ∃ flow',
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) rest = .ok flow' ∧
      (∀ l ∈ flow'.branches, l ∈ flow.branches) := by
  let ctx := fnCheckContextWithLabels source fn checkLabels
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  obtain ⟨f1, fT1, hF1, hT1, hEq1⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : ctx.localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1; subst f1
      obtain ⟨f2, fT2, hF2, hT2, hEq2⟩ := checkInstructions_cons_ok hT1
      have hF2Fall : ∃ k2, f2.fallthrough = some [kx, k2] := by
        cases hSecond with
        | erased =>
            have hVT : (AbiKind.erased.valueType == ValueType.i32) = true := rfl
            simp only [checkInstruction, hVT, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF2
            subst f2; exact ⟨.erased, rfl⟩
        | localGet y =>
            rw [symbolicValidatorLocalGet] at hF2
            cases hLy : ctx.localKind? y with
            | none => simp [hLy] at hF2
            | some ky => simp only [hLy, Except.ok.injEq] at hF2; subst f2; exact ⟨ky, rfl⟩
      obtain ⟨k2, hFall2⟩ := hF2Fall
      rw [hFall2] at hT2
      obtain ⟨f3, fRest, hF3, hFRest, hEq3⟩ := checkInstructions_cons_ok hT2
      rw [symbolicValidatorCall] at hF3
      cases hSig : ctx.callSignature? (.runtime op) with
      | none => simp [hSig] at hF3
      | some sig =>
          have hSigEq : sig = op.signature := by
            simp only [ctx, fnCheckContextWithLabels, fnCheckContext, validationContext,
              CheckContext.callSignature?, CheckIndex.callSignature?] at hSig
            split at hSig <;> simp_all
          subst sig
          rw [hSig, hOpSig] at hF3
          cases hPop : popKinds ctx.function.name [kx, k2] [p1, p2] with
          | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hF3
          | ok rem =>
              have hRem : rem = [] := by
                unfold popKinds at hPop
                simp only [List.length_cons, List.length_nil, Nat.lt_irrefl, ↓reduceIte,
                  Nat.sub_self, List.take_zero] at hPop
                split at hPop
                · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
                · simp [throw, throwThe, MonadExceptOf.throw] at hPop
              subst rem
              simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
                Functor.map, Except.map, Except.ok.injEq] at hF3
              subst f3
              refine ⟨fRest, by simpa using hFRest, fun l hl => ?_⟩
              rw [hEq1, hEq2, hEq3]
              exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hl))

theorem checkInstructions_objectTag_ifElse_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {x : FVarId} {c : UInt64} {thenB elseB : List Instruction} {flow : Flow}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      [.localGet x, .call (.runtime .getTag), .i64Const .uint64 c, .i64Eq,
        .ifElse thenB elseB] = .ok flow) :
    (∃ k, findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some k ∧ k.isObjectLike = true) ∧
    (∃ ft, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) thenB = .ok ft ∧
      (∀ l ∈ ft.branches, l ∈ flow.branches)) ∧
    (∃ fe, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) elseB = .ok fe ∧
      (∀ l ∈ fe.branches, l ∈ flow.branches)) := by
  let ctx := fnCheckContextWithLabels source fn checkLabels
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  obtain ⟨f1, ft1, hF1, hT1, hEq1⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : ctx.localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1; subst f1
      obtain ⟨f2, ft2, hF2, hT2, hEq2⟩ := checkInstructions_cons_ok hT1
      rw [symbolicValidatorCall] at hF2
      cases hSig : ctx.callSignature? (.runtime .getTag) with
      | none => simp [hSig] at hF2
      | some sig =>
          rw [hSig] at hF2
          have hSigEq : sig = RuntimeOp.getTag.signature := by
            simp only [ctx, fnCheckContextWithLabels, fnCheckContext, validationContext,
              CheckContext.callSignature?, CheckIndex.callSignature?] at hSig
            split at hSig <;> simp_all
          subst sig
          simp only [RuntimeOp.signature, Option.map, List.nil_append] at hF2
          cases hPop : popKinds ctx.function.name [kx] [.tobject] with
          | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hF2
          | ok rem =>
              have hObjLike : kx.isObjectLike = true ∧ rem = [] := by
                unfold popKinds at hPop
                simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
                  List.take_zero, List.drop_zero] at hPop
                by_cases hM : stackMatches [kx] [.tobject] = true
                · simp only [hM, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPop
                  have hCompat : kx.leanCompatible .tobject = true := by
                    simpa [stackMatches] using hM
                  have hObj : kx.isObjectLike = true := by
                    cases kx <;> simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at hCompat ⊢
                  exact ⟨hObj, hPop.symm⟩
                · simp [hM, throw, throwThe, MonadExceptOf.throw] at hPop
              obtain ⟨hObj, rfl⟩ := hObjLike
              simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
                Functor.map, Except.map, Except.ok.injEq] at hF2
              subst f2
              obtain ⟨f3, ft3, hF3, hT3, hEq3⟩ := checkInstructions_cons_ok hT2
              have hVT64 : (AbiKind.uint64.valueType == ValueType.i64) = true := rfl
              simp only [checkInstruction, hVT64, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF3
              subst f3
              obtain ⟨f4, ft4, hF4, hT4, hEq4⟩ := checkInstructions_cons_ok hT3
              have hF4Eq : f4 = { fallthrough := some [.uint32] } := by
                have hEval4 : checkInstruction ctx (some [.uint64, .uint64]) .i64Eq =
                    .ok { fallthrough := some [.uint32] } := rfl
                simp only [Option.map, List.nil_append, List.cons_append] at hF4
                rw [hEval4] at hF4; exact (Except.ok.inj hF4).symm
              subst f4
              obtain ⟨f5, f6, hF5, hF6, hEq5⟩ := checkInstructions_cons_ok hT4
              simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind,
                popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines] at hF5
              obtain ⟨ft, hFt, hF5⟩ := bind_success hF5
              obtain ⟨fe, hFe, hF5⟩ := bind_success hF5
              obtain ⟨mf, _, hF5⟩ := bind_success hF5
              have hF5Br : f5.branches = ft.branches ++ fe.branches := by
                cases mf with
                | none =>
                    simp only [pure, Except.pure, Except.ok.injEq] at hF5; rw [← hF5]
                | some act =>
                    dsimp only at hF5
                    split at hF5
                    · simp only [pure, Except.pure, Except.ok.injEq] at hF5; rw [← hF5]
                    · simp [throw, throwThe, MonadExceptOf.throw] at hF5
              have hFindLk : findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some kx := by
                rw [← fnCheckContextWithLabels_localKind?_eq hNodup]; exact hLk
              have hSub : ∀ l ∈ f5.branches, l ∈ flow.branches := by
                intro l hl
                rw [hEq1, hEq2, hEq3, hEq4, hEq5]
                simp [hl]
              exact ⟨⟨kx, hFindLk, hObj⟩,
                ⟨ft, hFt, fun l hl => hSub l (by rw [hF5Br]; exact List.mem_append_left _ hl)⟩,
                ⟨fe, hFe, fun l hl => hSub l (by rw [hF5Br]; exact List.mem_append_right _ hl)⟩⟩

theorem checkInstructions_scalarUInt8_ifElse_labels {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {x : FVarId} {c : UInt32} {thenB elseB : List Instruction} {flow : Flow}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      [.localGet x, .i32Const .uint8 c, .i32Eq, .ifElse thenB elseB] = .ok flow) :
    findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some .uint8 ∧
    (∃ ft, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) thenB = .ok ft ∧
      (∀ l ∈ ft.branches, l ∈ flow.branches)) ∧
    (∃ fe, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) elseB = .ok fe ∧
      (∀ l ∈ fe.branches, l ∈ flow.branches)) := by
  let ctx := fnCheckContextWithLabels source fn checkLabels
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  obtain ⟨f1, ft1, hF1, hT1, hEq1⟩ := checkInstructions_cons_ok hOk
  rw [symbolicValidatorLocalGet] at hF1
  cases hLk : ctx.localKind? x with
  | none => simp [hLk] at hF1
  | some kx =>
      simp only [hLk, Except.ok.injEq] at hF1; subst f1
      obtain ⟨f2, ft2, hF2, hT2, hEq2⟩ := checkInstructions_cons_ok hT1
      have hVT8 : (AbiKind.uint8.valueType == ValueType.i32) = true := rfl
      simp only [checkInstruction, hVT8, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hF2
      subst f2
      obtain ⟨f3, ft3, hF3, hT3, hEq3⟩ := checkInstructions_cons_ok hT2
      have hKxEq : kx = .uint8 ∧ f3 = { fallthrough := some [.uint32] } := by
        simp only [Option.map, List.nil_append, List.cons_append] at hF3
        cases kx with
        | uint8 =>
            have hEval3 : checkInstruction ctx (some [.uint8, .uint8]) .i32Eq =
                .ok { fallthrough := some [.uint32] } := rfl
            rw [hEval3] at hF3; exact ⟨rfl, (Except.ok.inj hF3).symm⟩
        | _ =>
            simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
              Functor.map, Except.map, AbiKind.valueType, AbiKind.refines,
              List.length_cons, List.length_nil,
              throw, throwThe, MonadExceptOf.throw] at hF3
            cases hF3
      obtain ⟨rfl, rfl⟩ := hKxEq
      obtain ⟨f4, f5, hF4, hF5, hEq4⟩ := checkInstructions_cons_ok hT3
      simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind,
        popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines] at hF4
      obtain ⟨ft, hFt, hF4⟩ := bind_success hF4
      obtain ⟨fe, hFe, hF4⟩ := bind_success hF4
      obtain ⟨mf, _, hF4⟩ := bind_success hF4
      have hF4Br : f4.branches = ft.branches ++ fe.branches := by
        cases mf with
        | none => simp only [pure, Except.pure, Except.ok.injEq] at hF4; rw [← hF4]
        | some act =>
            dsimp only at hF4
            split at hF4
            · simp only [pure, Except.pure, Except.ok.injEq] at hF4; rw [← hF4]
            · simp [throw, throwThe, MonadExceptOf.throw] at hF4
      have hFindLk : findLocalKind? (fn.params.toList ++ fn.locals.toList) x = some .uint8 := by
        rw [← fnCheckContextWithLabels_localKind?_eq hNodup]; exact hLk
      have hSub : ∀ l ∈ f4.branches, l ∈ flow.branches := by
        intro l hl
        rw [hEq1, hEq2, hEq3, hEq4]
        simp [hl]
      exact ⟨hFindLk,
        ⟨ft, hFt, fun l hl => hSub l (by rw [hF4Br]; exact List.mem_append_left _ hl)⟩,
        ⟨fe, hFe, fun l hl => hSub l (by rw [hF4Br]; exact List.mem_append_right _ hl)⟩⟩

/-- Symbolic validation decomposition for `.jp` lowering `[.block lbl entryCode] ++ bodyCode`.
If `entryCode` can branch to `lbl`, then `bodyCode` is validated from `some []`
with every outgoing branch of `bodyCode` contained in `flow.branches`. -/
theorem checkInstructions_jp_inv {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {checkLabels : List Fir.Wasm.LabelTarget} {lbl : FVarId}
    {entryCode bodyCode : List Instruction} {flow : Flow}
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      ([.block lbl entryCode] ++ bodyCode) = .ok flow) :
    ∃ entryFlow,
      checkInstructions
        (fnCheckContextWithLabels source fn ({ fvarId := lbl, stack? := some [] } :: checkLabels))
        (some []) entryCode = .ok entryFlow ∧
      (∀ l ∈ entryFlow.branches, l.name ≠ lbl.name → l ∈ flow.branches) ∧
      ((∃ l ∈ entryFlow.branches, l.name = lbl.name) →
        ∃ bodyFlow,
          checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) bodyCode =
            .ok bodyFlow ∧
          (∀ l ∈ bodyFlow.branches, l ∈ flow.branches)) := by
  let ctx := fnCheckContextWithLabels source fn checkLabels
  change checkInstructions ctx (some []) (.block lbl entryCode :: bodyCode) = .ok flow at hOk
  obtain ⟨fBlk, fBody, hFBlk, hFBody, hEqFlow⟩ := checkInstructions_cons_ok hOk
  simp only [checkInstruction] at hFBlk
  obtain ⟨entryFlow, hEntry, hFBlk⟩ := bind_success hFBlk
  have hFBlkOk : ∃ normal : Bool,
      fBlk = { fallthrough := if normal || entryFlow.branches.any (·.name == lbl.name) then some [] else none
               branches := entryFlow.branches.filter (·.name != lbl.name) } := by
    cases hFT : entryFlow.fallthrough with
    | none =>
        simp only [hFT, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at hFBlk
        exact ⟨false, hFBlk.symm⟩
    | some actual =>
        simp only [hFT] at hFBlk
        split at hFBlk
        · simp only [pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at hFBlk
          exact ⟨true, hFBlk.symm⟩
        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFBlk
  obtain ⟨normal, hFBlkEq⟩ := hFBlkOk
  refine ⟨entryFlow, hEntry, ?_, ?_⟩
  · intro l hl hNe
    rw [hEqFlow, hFBlkEq]
    apply List.mem_append_left
    exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hNe⟩
  · rintro ⟨l, hl, hName⟩
    have hCaught : entryFlow.branches.any (·.name == lbl.name) = true :=
      List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr hName⟩
    have hFall : fBlk.fallthrough = some [] := by
      rw [hFBlkEq]; simp [hCaught]
    rw [hFall] at hFBody
    refine ⟨fBody, hFBody, fun l' hl' => ?_⟩
    rw [hEqFlow]; exact List.mem_append_right _ hl'

/-! ## 2. Persistent-heap preservation for updates, delete, and boxing -/

theorem persistentPreserved_modifyCtor_gen {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
    (hMod : Spec.modifyCtor h v f = .ok h') :
    PersistentPreserved h h' := by
  obtain ⟨l, cell, k, k', _, atCell, _, excl, _, _, rfl⟩ := spec_modifyCtor_decompose hMod
  have nonPers : cell.persistent = false := by
    unfold Spec.HeapCell.exclusive at excl
    cases hP : cell.persistent <;> simp [hP] at excl ⊢
  exact persistentPreserved_setIfInBounds_of_nonPersistent atCell nonPers

theorem persistentPreserved_del_gen {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hDel : specDel h v = .ok h') :
    PersistentPreserved h h' := by
  cases v with
  | erased =>
      simp [specDel, pure, Except.pure] at hDel
      subst h'; exact persistentPreserved_refl h
  | scalar _ => simp [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at hDel
  | object ref =>
      cases ref with
      | tagged _ _ => simp [specDel, Spec.need, Spec.Value.loc?, Bind.bind, Except.bind] at hDel
      | heap l =>
          unfold specDel Spec.need Spec.ensure at hDel
          simp only [Spec.Value.loc?, Bind.bind, Except.bind] at hDel
          cases live : Spec.live h l with
          | error _ => simp [live] at hDel
          | ok cell =>
              obtain ⟨atCell, _⟩ := spec_live_iff.mp live
              simp only [live] at hDel
              cases hObj : cell.object with
              | ctor c =>
                  simp only [hObj] at hDel
                  cases excl : cell.exclusive with
                  | false => simp [excl] at hDel
                  | true =>
                      simp only [excl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDel
                      subst h'
                      have nonPers : cell.persistent = false := by
                        unfold Spec.HeapCell.exclusive at excl
                        cases hP : cell.persistent <;> simp [hP] at excl ⊢
                      exact persistentPreserved_setIfInBounds_of_nonPersistent atCell nonPers
              | _ => simp [hObj] at hDel

theorem persistentPreserved_payload_box {h h' : Spec.Heap .bits32}
    {sv : Spec.ScalarValue .bits32} {v : Spec.Value .bits32}
    (hBox : Payload.source h (.box sv) = .ok (h', v)) :
    PersistentPreserved h h' := by
  unfold Payload.source at hBox
  by_cases tag : sv.type.boxIsTagged .bits32
  · simp only [tag, ↓reduceIte] at hBox
    obtain ⟨_, _, hEq⟩ := Spec.bind_ok hBox
    cases hEq
    exact persistentPreserved_refl h
  · simp only [tag, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hBox
    have hHeap : h' = (Spec.alloc h (.boxed sv)).1 := (Prod.mk.inj hBox).1.symm
    rw [hHeap]
    exact persistentPreserved_alloc

/-! ## 3. Multi-frame `.box` execution (success OR genuine heap exhaustion cut) -/

private theorem option_impureType_beq_eq {a b : Option ImpureType} (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b with | none => rfl | some _ => cases h
  | some ta =>
      cases b with
      | none => cases h
      | some tb =>
          cases ta <;> cases tb <;>
            first | rfl | cases h | (rename_i s1 s2; cases s1 <;> cases s2 <;> first | rfl | cases h)

/-- Decompose a source `.box` step without requiring `Spec.RC.fits`, needing only
that the declared let type is neither `.erased` nor `.void`. -/
theorem source_box_step_general {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st next : Spec.State .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {type : Expr} {x : FVarId}
    {tail : Spec.Code} {tDecl : ImpureType}
    (ctrl : st.control = .code sc (.let d tail))
    (boxed : d.value = .box type x)
    (hTy : ImpureType.ofExpr? d.type = some tDecl)
    (hKept : tDecl ≠ .erased ∧ tDecl ≠ .void)
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ scalar value,
      sc.get x = .ok (.scalar scalar) ∧
      ImpureType.ofExpr? type = some (.scalar scalar.type) ∧
      Payload.source st.rt.heap (.box scalar) = .ok (next.rt.heap, value) ∧
      value.matchesType tDecl = true ∧
      (∃ obj, value = .object obj) ∧
      next = { st with
        rt.heap := next.rt.heap
        control := .code (Spec.boundScope sc d.fvarId value) tail } := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t', hNeedT, eval⟩ := Spec.bind_ok eval
  have hTSame : t' = tDecl := Option.some.inj ((Spec.need_ok hNeedT).symm.trans hTy)
  subst t'
  dsimp only at eval
  rw [boxed] at eval
  obtain ⟨operand, hGet, eval⟩ := Spec.bind_ok eval
  cases operand with
  | object _ => cases eval
  | erased => cases eval
  | scalar scalar =>
      obtain ⟨_, hAnnEns, eval⟩ := Spec.bind_ok eval
      have hAnn : ImpureType.ofExpr? type = some (.scalar scalar.type) :=
        option_impureType_beq_eq (Spec.ensure_ok hAnnEns)
      have hCond : (tDecl == .erased || tDecl == .void) = false := by
        cases tDecl <;> first | exact False.elim (hKept.1 rfl) | exact False.elim (hKept.2 rfl) | rfl
      by_cases tagged : scalar.type.boxIsTagged .bits32
      · simp only [tagged, ↓reduceIte] at eval
        obtain ⟨tv, hTag, eval⟩ := Spec.bind_ok eval
        obtain ⟨⟨h1, v1⟩, hPair, eval⟩ := Spec.bind_ok eval
        cases hPair
        unfold Spec.continueLet Spec.checkedValue at eval
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at eval
        obtain ⟨v2, hChk, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, hEns, hRet⟩ := Spec.bind_ok hChk
        cases hRet; cases eval
        have hMatch : tv.matchesType tDecl = true := Spec.ensure_ok hEns
        have hObj : ∃ obj, tv = .object obj := by
          unfold Spec.tag at hTag; split at hTag <;> cases hTag; exact ⟨_, rfl⟩
        have hPayload : Payload.source st.rt.heap (.box scalar) = .ok (st.rt.heap, tv) := by
          unfold Payload.source; simp only [tagged, ↓reduceIte]; rw [hTag]; rfl
        exact ⟨scalar, tv, hGet, hAnn, hPayload, hMatch, hObj, rfl⟩
      · simp only [tagged, Bool.false_eq_true, ↓reduceIte] at eval
        obtain ⟨⟨h1, v1⟩, hPair, eval⟩ := Spec.bind_ok eval
        have hPairEq : Spec.alloc st.rt.heap (.boxed scalar) = (h1, v1) := by
          cases hPair; rfl
        have hPayload : Payload.source st.rt.heap (.box scalar) = .ok (h1, v1) := by
          unfold Payload.source; simp only [tagged, Bool.false_eq_true, ↓reduceIte]
          rw [← hPairEq]; rfl
        have hObj : ∃ obj, v1 = .object obj := by
          have := (Prod.mk.inj hPairEq).2; rw [← this]; exact ⟨_, rfl⟩
        unfold Spec.continueLet Spec.checkedValue at eval
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at eval
        obtain ⟨v2, hChk, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, hEns, hRet⟩ := Spec.bind_ok hChk
        cases hRet; cases eval
        have hMatch : v1.matchesType tDecl = true := Spec.ensure_ok hEns
        exact ⟨scalar, v1, hGet, hAnn, hPayload, hMatch, hObj, rfl⟩

/-- Multi-frame `.box` execution on `returnMachine`: either succeeds in 3 steps
preserving `HeapRel`, `AddrMap`, `WithinCharge`, `PersistentPreserved`, and
`LocalImage`, OR traps on linear-memory exhaustion with a genuine `ValidCut`
at `time + 1` that rules out `SmallRun` under `WithinCharge`. -/
theorem box_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {type : Expr} {x : FVarId}
    {tail : Spec.Code} {tDecl : ImpureType}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (boxed : d.value = .box type x)
    (hTy : ImpureType.ofExpr? d.type = some tDecl)
    (hKept : tDecl ≠ .erased ∧ tDecl ≠ .void)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    (∃ v out mem am',
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := sFrames } ∧
      (∃ obj, v = .object obj) ∧
      v.matchesType tDecl = true ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧
      HeapRel tables next.rt.heap mem am' ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 3) =
        .inr ⟨replaceHeap store mem, .running out outer, wFrames⟩) ∨
    (∃ (failAt : Nat) (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
          initial failAt),
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        ¬ (heapBase + heapBytes next.rt.heap + reserve ≤ wordModulus)) ∧
      witness.stepIndex = failAt ∧
      classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness)) := by
  obtain ⟨scalar, v, hGet, hAnn, hPayload, hMatch, hObj, hNextEq⟩ :=
    source_box_step_general rfl boxed hTy hKept step
  obtain ⟨scalarKind, resultKind, _, hCompiledKind, _, hCodeShape⟩ := compiled_box boxed compiled
  have exactKind : scalarKind = (boxKind scalar).abiKind :=
    Except.ok.inj (hCompiledKind.symm.trans (checked_box_scalar_kind hAnn))
  subst scalarKind
  let op : RuntimeOp := .box (boxKind scalar).abiKind resultKind
  obtain ⟨cVal, hLocC, hScalarRel⟩ := image.reads trivial hGet
  obtain ⟨srcIdx, hSrcFound, hPhys⟩ := image.physical hLocC
  have hLoadCode : instructions source fn labels [.localGet x] = .ok [.localGet srcIdx] := by
    simp [FirTalos.instructions, FirTalos.instruction, hSrcFound, Bind.bind, Except.bind,
      pure, Except.pure]
  have hFullCode : instructions source fn labels
      ([.localGet x] ++ [.call (.runtime op), .localSet d.fvarId]) = .ok program := by
    simpa [op, hCodeShape] using emitted
  obtain ⟨preProg, postProg, hPreEmit, hPostEmit, rfl⟩ := split_program hFullCode
  have hPreEq : preProg = [.localGet srcIdx] := Except.ok.inj (hPreEmit.symm.trans hLoadCode)
  subst preProg
  obtain ⟨callIdx, destIdx, hCallIdx, hDestFound, hPostShape⟩ := adapted_call_set hPostEmit
  subst postProg
  have hInputKind : (boxInput scalar).kind = boxKind scalar := boxInput_kind scalar
  have hLaneEq : cVal.toLaneValue = (boxInput scalar).lane := scalar_lane hScalarRel
  have hDecoded : decodeBoxedScalar (boxKind scalar) (physicalOfLane cVal.toLaneValue) =
      .ok (boxInput scalar) := by
    rw [← hInputKind, hLaneEq]
    exact decodeBoxedScalar_physicalOfLane (boxInput scalar)
  have hStep1Exec : Wasm.execOne 1 target.wasmModule store ls (.localGet srcIdx) hosts.env =
      .Fallthrough store { ls with values := physicalOfLane cVal.toLaneValue :: ls.values } := by
    simp only [Wasm.execOne.eq_def, hPhys]
  let afterLoad : StructuredWasmState Host :=
    ⟨store, .running { ls with values := physicalOfLane cVal.toLaneValue :: ls.values }
      (.call callIdx :: .localSet destIdx :: outer), wFrames⟩
  have hAt1 : atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 1) =
      .inr afterLoad := by
    rw [atTime_succ, targetAt]
    simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal,
      hostedAtomic, ↓reduceIte, hStep1Exec, afterLoad]
  by_cases room : (Payload.box scalar).bytes ≤ wordModulus - store.host.runtime.heap.heapCursor
  · left
    obtain ⟨mem, addr, hRunBox⟩ := (Payload.box scalar).enough heap room
    obtain ⟨h', v', am', hSrc', hExt, hHeap', hValRel'⟩ := (Payload.box scalar).success heap hRunBox
    rw [hPayload] at hSrc'
    have hPairEq : (next.rt.heap, v) = (h', v') := Except.ok.inj hSrc'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPairEq
    have hSpent := (Payload.box scalar).spent heap hRunBox
    have hCost := (Payload.box scalar).cost hPayload
    have hInvoke : (boxFn (boxKind scalar) resultKind).invoke store
        [physicalOfLane cVal.toLaneValue] =
        .Return [.i32 (UInt32.ofNat addr.value)] (replaceHeap store mem) := by
      have hRunB : boxScalar store.host.runtime.heap (boxInput scalar) = .ok (mem, addr) := hRunBox
      unfold boxFn boxStep
      simp [hDecoded, hRunB, clearFailure, replaceHeap]
    have hSelected : FirTalos.Concrete.hostFn? op = some (boxFn (boxKind scalar) resultKind) := by
      simp [op]
    obtain ⟨destIdx', out, hDestFound', hUpd, hPars, hLocals, hStack, _, hCallRun⟩ :=
      call_set (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
        (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
        adapted resolved hPostEmit hSelected
        (by simp [op, RuntimeOp.signature]) (by simp [op, RuntimeOp.signature])
        hInvoke ls image.shape (fun _ => rfl) outer wFrames
    have hSameDest : destIdx' = destIdx := Option.some.inj (hDestFound'.symm.trans hDestFound)
    subst destIdx'
    have hDone := hCallRun initial (time + 1) (by simpa [afterLoad] using hAt1)
    let img' := image.assign hDestFound hExt hValRel' hUpd hPars hLocals
    refine ⟨v, out, mem, am', ?_, hObj, hMatch, persistentPreserved_payload_box hPayload,
      hExt, hHeap', ?_, ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩,
      hStack, by simpa [Nat.add_assoc] using hDone⟩
    · rw [hNextEq]
    · intro reserve hBudget
      have hRtEq : ({ control := Spec.Control.code sc (.let d tail), frames := sFrames, rt := rt } :
          Spec.State .bits32).rt.heap = rt.heap := rfl
      rw [hRtEq] at hCost
      omega
  · right
    have lack : wordModulus - store.host.runtime.heap.heapCursor < (Payload.box scalar).bytes :=
      Nat.lt_of_not_ge room
    have hFail : (Payload.box scalar).run store.host.runtime.heap =
        .error (.target (.addressSpaceExhausted
          (store.host.runtime.heap.heapCursor + (Payload.box scalar).bytes))) := by
      rcases (Payload.box scalar).insufficient heap lack with hEx | hOv
      · exact hEx
      · obtain ⟨_, _, _, hW⟩ := hOv
        -- `Payload.box` never overflows header fields
        exfalso
        dsimp only [Payload.run] at hW
        by_cases tag : scalar.type.boxIsTagged .bits32
        · simp [Payload.bytes, tag] at lack
        · have off := (boxInput_tagged scalar).trans (Bool.eq_false_iff.mpr tag)
          rw [boxScalar_of_tagged_disallowed _ _ off] at hW
          unfold allocateBoxedScalar at hW
          rw [Payload.bytes, ite_eq_right tag] at lack
          have hAl : align8 store.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor :=
            align8_eq_of_mod_eq_zero _ heap.frontier.cursorAligned
          have hMin := align8_ge (headerBytes + boxedPayloadBytes)
          unfold MemoryState.allocateObject MemoryState.allocate at hW
          dsimp only at hW
          rw [align8_align8, hAl, ite_eq_right (by unfold boxScalarAllocationBytes at lack; omega),
            ite_eq_left (by unfold boxScalarAllocationBytes at lack; omega)] at hW
          unfold liftMemory ConcreteError.ofMemory at hW
          cases hW
    have hSelected : FirTalos.Concrete.hostFn? op = some (boxFn (boxKind scalar) resultKind) := by
      simp [op]
    have hTrapInvoke : ∃ message, (boxFn (boxKind scalar) resultKind).invoke store
        [physicalOfLane cVal.toLaneValue] =
        .Trap (failedStore store (Payload.box scalar).bytes) message := by
      have hRunB : boxScalar store.host.runtime.heap (boxInput scalar) =
          .error (.target (.addressSpaceExhausted
            (store.host.runtime.heap.heapCursor + (Payload.box scalar).bytes))) := hFail
      unfold boxFn boxStep
      simp only [hDecoded, hRunB, clearFailure, FirTalos.Concrete.trap, ConcreteError.toTrap,
        failedStore]
      exact ⟨_, rfl⟩
    obtain ⟨message, hInvokeTrap⟩ := hTrapInvoke
    obtain ⟨row, hFoundImp, _⟩ := runtimeImport_at_of_callIndex hCallIdx
    obtain ⟨hExecTrap, hStepTrap⟩ :=
      trap_step (args := [physicalOfLane cVal.toLaneValue]) hostedAtomic
        (fun s => s.host.runtime.trace) (readReturn cache)
        (classifyHeapTrap (viewEvents id) trap) adapted resolved hCallIdx hSelected
        (by simp [op, RuntimeOp.signature]) hInvokeTrap ls ls.values
        (.localSet destIdx :: outer) wFrames
    have hPath1 : FinitePath (StructuredWasmStep target.wasmModule hosts.env) (time + 1) initial afterLoad :=
      finitePath_of_atTime_returnMachine hAt1
    let cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
        initial (time + 1) := {
      state := afterLoad
      path := hPath1
      locals := { ls with values := physicalOfLane cVal.toLaneValue :: ls.values }
      id := callIdx
      rest := .localSet destIdx :: outer
      control := rfl
      imp := importDecl row
      imported := adaptedImport_at adapted hFoundImp
      trapStore := failedStore store (Payload.box scalar).bytes
      message := message
      failed := by simpa using hExecTrap }
    have hClass := classified (observe := viewEvents id) (fallback := trap)
      (initial := store) (n := time + 1) lack
    let witness : ExhaustionWitness :=
      ⟨.heapMemory, "allocateObject", time + 1, (Payload.box scalar).bytes,
        wordModulus - store.host.runtime.heap.heapCursor, lack⟩
    have hStop : atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 1 + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness) := by
      rw [atTime_succ, hAt1]
      have hStep' := hStepTrap (time + 1)
      simpa [returnMachine, afterLoad, hClass, viewEvents, id, witness, cut] using hStep'
    have hCost := (Payload.box scalar).cost hPayload
    have hRtEq : ({ control := Spec.Control.code sc (.let d tail), frames := sFrames, rt := rt } :
        Spec.State .bits32).rt.heap = rt.heap := rfl
    rw [hRtEq] at hCost
    refine ⟨time + 1, witness, cut, ?_, rfl, hClass, ⟨afterLoad, hAt1⟩, hStop⟩
    intro reserve hBudget hFits
    omega

/-- Multi-frame heap-allocating constructor (`refCtor`) step parameterized by an
arbitrary additive `reserve : Nat` (supports both `WithinCharge` and `WithinBudget`). -/
theorem refCtor_step_exec_frames_budget
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {n time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (ctor : d.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    (∃ v out mem am',
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := sFrames } ∧
      (∃ obj, v = .object obj) ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧
      HeapRel tables next.rt.heap mem am' ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + (raw.size + 2)) = .inr ⟨replaceHeap store mem, .running out outer, wFrames⟩) ∨
    (∃ (failAt : Nat) (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
          initial failAt),
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        ¬ (heapBase + heapBytes next.rt.heap + reserve ≤ wordModulus)) ∧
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
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target
        hosts store outer wFrames accepted admissible entryArgs owned reached rfl ctor ref step
        compiled emitted image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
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
        (fun _ => rfl) outer wFrames
    have atCall := load initial time targetAt
    have done := times initial (time + raw.size) atCall
    rw [show time + raw.size + 2 = time + (raw.size + 2) by omega] at done
    let img' := image.assign found ext val update pars locals
    refine ⟨alloc.2, out, mem, am', ?_, ⟨.heap rt.heap.size, rfl⟩, ?_, ext, ?_, ?_,
      ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩, values, done⟩
    · rw [state]
    · rw [heapEq]; exact persistentPreserved_alloc
    · rw [heapEq]; exact heap'
    · intro reserve budget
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
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target
        hosts store outer wFrames accepted admissible entryArgs owned reached rfl ctor ref step
        compiled emitted image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨cut, classified, stopped, _⟩ :=
      constructor_exhaustion (observe := viewEvents id) (isAtomic := hostedAtomic)
        (terminal := readReturn cache) (fallback := trap)
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl) adapted resolved heap lack
        prior targetAt
    refine ⟨time + raw.size, allocWitness store (time + raw.size) info lack, cut, ?_, rfl,
      classified, ⟨_, load initial time targetAt⟩, stopped⟩
    intro reserve budget fitsRoom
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

/-! ## 4. Multi-frame `.erased` let-binding execution -/

theorem erased_step_exec_frames
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (hErased : d.value = .erased)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ out,
      code = [.i32Const .erased 0] ∧
      next = ⟨.code (Spec.boundScope sc d.fvarId .erased) tail, sFrames, rt⟩ ∧
      Nonempty (LocalImage am (Spec.boundScope sc d.fvarId .erased) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 2) =
        .inr ⟨store, .running out outer, wFrames⟩ := by
  have hCodeEq : code = [.i32Const .erased 0] := by
    unfold compileLetValue at compiled
    rw [hErased] at compiled
    obtain ⟨_, _, compiled⟩ := bind_success compiled
    simp only [pure, Except.pure, Except.ok.injEq] at compiled
    exact compiled.symm
  subst hCodeEq
  have hNextEq : next = ⟨.code (Spec.boundScope sc d.fvarId .erased) tail, sFrames, rt⟩ := by
    have hEval := evalLet_of_step rfl step
    unfold Spec.evalLet at hEval
    obtain ⟨t, _, hEval⟩ := Spec.bind_ok hEval
    dsimp only at hEval
    rw [hErased] at hEval
    obtain ⟨⟨h1, v1⟩, hPair, hEval⟩ := Spec.bind_ok hEval
    cases hPair
    unfold Spec.continueLet Spec.checkedValue at hEval
    split at hEval
    · obtain ⟨v2, hChk, hEval⟩ := Spec.bind_ok hEval
      obtain ⟨_, _, hRet⟩ := Spec.bind_ok hChk
      cases hRet; cases hEval; rfl
    · obtain ⟨v2, hChk, hEval⟩ := Spec.bind_ok hEval
      obtain ⟨_, _, hRet⟩ := Spec.bind_ok hChk
      cases hRet; cases hEval; rfl
  simp only [List.cons_append, List.nil_append, instructions, instruction,
    Bind.bind, Except.bind, pure, Except.pure] at emitted
  cases hSlot : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId with
  | none => simp [hSlot, throw, throwThe, MonadExceptOf.throw] at emitted
  | some destIdx =>
      simp only [hSlot, Except.ok.injEq] at emitted
      subst program
      have hValid : destIdx < ls.params.length + ls.locals.length := by
        simpa [image.shape] using findFVar?_lt_length hSlot
      let pushed : Wasm.Locals := { ls with values := .i32 0 :: ls.values }
      obtain ⟨out, hSetOk⟩ := locals_set?_exists (locals := pushed) (value := .i32 0) hValid
      have hExec1 : Wasm.execOne 1 target.wasmModule store ls (.const 0) hosts.env =
          .Fallthrough store pushed := by
        simp [Wasm.execOne.eq_def, pushed]
      have hExec2 : Wasm.execOne 1 target.wasmModule store pushed (.localSet destIdx) hosts.env =
          .Fallthrough store { out with values := ls.values } := by
        simp only [Wasm.execOne.eq_def, pushed, hSetOk]
      have hAt2 : atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 2) =
          .inr ⟨store, .running { out with values := ls.values } outer, wFrames⟩ := by
        rw [atTime_succ, atTime_succ, targetAt]
        simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal,
          hostedAtomic, ↓reduceIte, hExec1, hExec2]
      have hLens := locals_lengths_of_set? hSetOk
      have hUpd : LocalUpdate ls { out with values := ls.values } destIdx
          (physicalOfLane (ConcreteValue.word32 Word32.zero).toLaneValue) := by
        have hU := localUpdate_of_set? hSetOk
        exact ⟨by simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.zero] using hU.1,
          fun {j} hj => hU.2 hj⟩
      let img' := image.assign hSlot (.refl _) .erased hUpd hLens.1 hLens.2
      exact ⟨{ out with values := ls.values }, rfl, hNextEq,
        ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩, rfl, hAt2⟩

/-! ## 5. Unconditional multi-frame updates and shallow deletion on `returnMachine` -/

theorem oset_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {x : FVarId} {i : Nat} {arg : Spec.Arg} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.oset x i arg tail), sFrames, rt⟩ = .inr next)
    (compiled : compileCode ctx (.oset x i arg tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (heap : MemRel reuse tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ secondInstr fieldKind restCode restProg mem,
      DeclArgInst secondInstr ∧
      compileCode ctx tail = .ok restCode ∧
      instructions source fn labels restCode = .ok restProg ∧
      code = (.localGet x :: secondInstr :: [.call (.runtime (.objectSet i fieldKind))]) ++ restCode ∧
      next = { rt := { rt with heap := next.rt.heap }, control := .code sc tail, frames := sFrames } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      MemRel reuse tables next.rt.heap mem am ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 3) =
        .inr ⟨replaceHeap store mem, .running ls (restProg ++ outer), wFrames⟩ := by
  obtain ⟨objVal, fieldVal, hObj, hArg, fieldNonScalar, hMod, hNextEq⟩ := source_oset_step rfl step
  obtain ⟨fieldCode, fieldKind, restCode, hCompileArg, hCompiledTail, hCodeEq⟩ :=
    compileCode_oset_inv compiled
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program (hCodeEq ▸ emitted)
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
  obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
  have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
      ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
    intro idx found'
    cases Option.some.inj (found'.symm.trans found1)
    simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
  have argPrepared : ∃ (w : Word32) (secondInstr : Fir.Wasm.Instruction),
      fieldCode = [secondInstr] ∧ DeclArgInst secondInstr ∧ SpecObjectRel am w fieldVal ∧
      (∀ instr2, instruction source fn labels secondInstr = .ok instr2 →
        ∀ n nextRest,
          returnMachine cache trap target.wasmModule hosts.env n
            ⟨store, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
              (instr2 :: nextRest), wFrames⟩ =
          .inr ⟨store, .running
            { ls with values := Wasm.Value.i32 (UInt32.ofNat w.value) ::
                Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
            nextRest, wFrames⟩) := by
    cases arg with
    | type _ h => nomatch h
    | erased =>
        simp only [Spec.Scope.arg, Except.ok.injEq] at hArg; subst fieldVal
        simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hCompileArg
        obtain ⟨rfl, rfl⟩ := hCompileArg
        refine ⟨Word32.zero, .i32Const .erased 0, rfl, .erased, .erased, ?_⟩
        intro instr2 hIns n nextRest
        simp only [instruction, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
        have execConst : Wasm.execOne 1 target.wasmModule store
            { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
            (.const 0) hosts.env =
            .Fallthrough store
              { ls with values := Wasm.Value.i32 (UInt32.ofNat Word32.zero.value) ::
                  Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
          simp [Wasm.execOne.eq_def, Word32.zero]
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, execConst]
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
                refine ⟨w, .localGet y, rfl, .localGet y, objField, ?_⟩
                intro instr2 hIns n nextRest
                simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
                have physWord2 : ls.get idx2 = some (.i32 (UInt32.ofNat w.value)) := by
                  simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys2
                have execGet : Wasm.execOne 1 target.wasmModule store
                    { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
                    (.localGet idx2) hosts.env =
                    .Fallthrough store
                      { ls with values := Wasm.Value.i32 (UInt32.ofNat w.value) ::
                          Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
                  simp only [Wasm.execOne.eq_def, show Wasm.Locals.get
                    { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
                    some (.i32 (UInt32.ofNat w.value)) from physWord2]
                simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, execGet]
            | word64 _ => cases relField with | uint64 => exact False.elim (fieldNonScalar _ rfl)
            | float32 _ => cases relField with | float32 => exact False.elim (fieldNonScalar _ rfl)
            | float64 _ => cases relField with | float => exact False.elim (fieldNonScalar _ rfl)
  obtain ⟨w, secondInstr, rfl, hSecond, objField, exec2⟩ := argPrepared
  obtain ⟨mem, invoke, cursor, postHeap⟩ :=
    heap.objectSet (k := fieldKind) relObj objField hMod
  have done := exec_binary_void_call (op := .objectSet i fieldKind)
    (hf := reuse.wrap (.objectSet i fieldKind) (objectSetFn i fieldKind)) (isAtomic := hostedAtomic)
    (trace := fun s => s.host.runtime.trace) (terminal := readReturn cache)
    (classify := classifyHeapTrap (viewEvents id) trap)
    (rest := last ++ outer) (frames := wFrames)
    adapted resolved emitFirst ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans rfl) rfl rfl load1 exec2 ((Hosting.wrap_objectSet heap relObj objField hMod).trans invoke) (fun _ => rfl)
  rw [List.append_assoc] at targetAt
  have hLater := atTime_compose_returnMachine targetAt done
  refine ⟨secondInstr, fieldKind, restCode, last, mem, hSecond, hCompiledTail, emitLast,
    hCodeEq, hNextEq, persistentPreserved_modifyCtor_gen hMod, postHeap, ?_, hLater⟩
  intro reserve hCharge
  rw [cursor, heapBytes_modifyCtor (fun c c' ok => by
    unfold Spec.ensure at ok; split at ok
    · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok; subst c'; simp
    · simp [bind, Except.bind] at ok) hMod]
  exact hCharge

theorem uset_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {x : FVarId} {i : Nat} {y : FVarId} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.uset x i y tail), sFrames, rt⟩ = .inr next)
    (compiled : compileCode ctx (.uset x i y tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (heap : MemRel reuse tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ restCode restProg mem,
      compileCode ctx tail = .ok restCode ∧
      instructions source fn labels restCode = .ok restProg ∧
      code = [.localGet x, .localGet y, .call (.runtime (.usizeSet i))] ++ restCode ∧
      next = { rt := { rt with heap := next.rt.heap }, control := .code sc tail, frames := sFrames } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      MemRel reuse tables next.rt.heap mem am ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 3) =
        .inr ⟨replaceHeap store mem, .running ls (restProg ++ outer), wFrames⟩ := by
  obtain ⟨objVal, u, hObj, hY, hMod, hNextEq⟩ := source_uset_step rfl step
  obtain ⟨restCode, hCompiledTail, hCodeEq⟩ := compileCode_uset_inv compiled
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program (hCodeEq ▸ emitted)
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
  | usize =>
      obtain ⟨idx2, found2, phys2⟩ := image.physical localY
      have physU : ls.get idx2 = some (.i32 (UInt32.ofBitVec u)) := by
        simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32_value,
          UInt32.ofNat_toNat] using phys2
      have exec2 : ∀ instr2, instruction source fn labels (.localGet y) = .ok instr2 →
          ∀ n nextRest,
            returnMachine cache trap target.wasmModule hosts.env n
              ⟨store, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
                (instr2 :: nextRest), wFrames⟩ =
            .inr ⟨store, .running
              { ls with values := Wasm.Value.i32 (UInt32.ofBitVec u) ::
                  Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
              nextRest, wFrames⟩ := by
        intro instr2 hIns n nextRest
        simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
        have execGet : Wasm.execOne 1 target.wasmModule store
            { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
            (.localGet idx2) hosts.env =
            .Fallthrough store
              { ls with values := Wasm.Value.i32 (UInt32.ofBitVec u) ::
                  Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
          simp only [Wasm.execOne.eq_def, show Wasm.Locals.get
            { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
            some (.i32 (UInt32.ofBitVec u)) from physU]
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, execGet]
      obtain ⟨mem, invoke, cursor, postHeap⟩ := heap.usizeSet relObj hMod
      have done := exec_binary_void_call (op := .usizeSet i) (hf := reuse.wrap (.usizeSet i) (usizeSetFn i))
        (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
        (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
        (rest := last ++ outer) (frames := wFrames)
        adapted resolved emitFirst ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans rfl) rfl rfl load1 exec2 ((Hosting.wrap_usizeSet heap relObj hMod).trans invoke) (fun _ => rfl)
      rw [List.append_assoc] at targetAt
      have hLater := atTime_compose_returnMachine targetAt done
      refine ⟨restCode, last, mem, hCompiledTail, emitLast, hCodeEq, hNextEq,
        persistentPreserved_modifyCtor_gen hMod, postHeap, ?_, hLater⟩
      intro reserve hCharge
      rw [cursor, heapBytes_modifyCtor (fun c c' ok => by
        obtain ⟨_, _, hRet⟩ := Spec.bind_ok ok; cases hRet; simp) hMod]
      exact hCharge

theorem sset_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {x : FVarId} {width offset : Nat} {y : FVarId}
    {ty : Expr} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (hLocalKinds : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.sset x width offset y ty tail), sFrames, rt⟩ = .inr next)
    (compiled : compileCode ctx (.sset x width offset y ty tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (kindSound : KindSound (fn.params.toList ++ fn.locals.toList) sc)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (heap : MemRel reuse tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ fieldKind restCode restProg mem,
      compileCode ctx tail = .ok restCode ∧
      instructions source fn labels restCode = .ok restProg ∧
      code = [.localGet x, .localGet y, .call (.runtime (.scalarSet width offset fieldKind))] ++ restCode ∧
      next = { rt := { rt with heap := next.rt.heap }, control := .code sc tail, frames := sFrames } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      MemRel reuse tables next.rt.heap mem am ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 3) =
        .inr ⟨replaceHeap store mem, .running ls (restProg ++ outer), wFrames⟩ := by
  obtain ⟨objVal, sv, hObj, hY, notUSize, hMod, hNextEq⟩ := source_sset_step rfl step
  obtain ⟨fieldKind, restCode, hLocalKind, hCompiledTail, hCodeEq⟩ := compileCode_sset_inv compiled
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program (hCodeEq ▸ emitted)
  have hNotReuse : fieldKind ≠ .reuseToken := by
    intro hRT
    subst fieldKind
    obtain ⟨_, _, _, hEmCall, _⟩ := split_program (by
      simpa [List.cons_append, List.nil_append] using emitFirst :
      instructions source fn labels
        ([.localGet x, .localGet y] ++ [.call (.runtime (.scalarSet width offset .reuseToken))]) = .ok first)
    simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at hEmCall
    cases hCIdx : callIndex? source (.runtime (.scalarSet width offset .reuseToken)) with
    | none => simp [hCIdx, throw, throwThe, MonadExceptOf.throw] at hEmCall
    | some idx =>
        obtain ⟨row, hFound, hKey⟩ := runtimeImport_at_of_callIndex hCIdx
        obtain ⟨_, _, hHostFn, _⟩ := FirTalos.Concrete.resolveHostsIn_runtime_at resolved hFound hKey
        have hNone : FirTalos.Concrete.hostFn? (.scalarSet width offset .reuseToken) = none := rfl
        rw [FirTalos.Concrete.hostFnIn?_plain rfl reuse, hNone] at hHostFn; cases hHostFn
  have hFK : fieldKind = (scalarKind sv.type).abiKind := by
    rw [hLocalKinds] at hLocalKind
    have hVM := kindSound hY hLocalKind
    cases fieldKind with
    | reuseToken => exact False.elim (hNotReuse rfl)
    | _ =>
        cases sv <;>
          simp [ValueMatchesKind, Spec.ScalarValue.type, scalarKind, BoxedScalarKind.abiKind] at hVM notUSize ⊢
  subst fieldKind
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
  have exec2 : ∀ instr2, instruction source fn labels (.localGet y) = .ok instr2 →
      ∀ n nextRest,
        returnMachine cache trap target.wasmModule hosts.env n
          ⟨store, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
            (instr2 :: nextRest), wFrames⟩ =
        .inr ⟨store, .running
          { ls with values := physicalOfLane cY.toLaneValue ::
              Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
          nextRest, wFrames⟩ := by
    intro instr2 hIns n nextRest
    simp only [instruction, found2, pure, Except.pure, Except.ok.injEq] at hIns; subst instr2
    have execGet : Wasm.execOne 1 target.wasmModule store
        { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values }
        (.localGet idx2) hosts.env =
        .Fallthrough store
          { ls with values := physicalOfLane cY.toLaneValue ::
              Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } := by
      simp only [Wasm.execOne.eq_def, show Wasm.Locals.get
        { ls with values := Wasm.Value.i32 (UInt32.ofNat a.value) :: ls.values } idx2 =
        some (physicalOfLane cY.toLaneValue) from phys2]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, execGet]
  have selected : FirTalos.Concrete.hostFn? (.scalarSet width offset (scalarKind sv.type).abiKind) =
      some (scalarSetFn width offset (scalarKind sv.type).abiKind) := by
    cases hTy : sv.type with
    | usize => exact False.elim (notUSize hTy)
    | _ => rfl
  obtain ⟨mem, invoke, cursor, postHeap⟩ := heap.scalarSet relObj relY hMod
  have done := exec_binary_void_call (op := .scalarSet width offset (scalarKind sv.type).abiKind)
    (hf := reuse.wrap (.scalarSet width offset (scalarKind sv.type).abiKind) (scalarSetFn width offset (scalarKind sv.type).abiKind))
    (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
    (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
    (rest := last ++ outer) (frames := wFrames)
    adapted resolved emitFirst ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans (congrArg _ selected)) rfl rfl load1 exec2 ((Hosting.wrap_scalarSet heap relObj relY hMod).trans invoke) (fun _ => rfl)
  rw [List.append_assoc] at targetAt
  have hLater := atTime_compose_returnMachine targetAt done
  refine ⟨(scalarKind sv.type).abiKind, restCode, last, mem, hCompiledTail, emitLast,
    hCodeEq, hNextEq, persistentPreserved_modifyCtor_gen hMod, postHeap, ?_, hLater⟩
  intro reserve hCharge
  rw [cursor, heapBytes_modifyCtor (fun _ _ ok => ctor_write_sizes ok) hMod]
  exact hCharge

theorem setTag_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {x : FVarId} {tag : Nat} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.setTag x tag tail), sFrames, rt⟩ = .inr next)
    (compiled : compileCode ctx (.setTag x tag tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (heap : MemRel reuse tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ restCode restProg mem,
      compileCode ctx tail = .ok restCode ∧
      instructions source fn labels restCode = .ok restProg ∧
      code = [.localGet x, .call (.runtime (.setTag tag))] ++ restCode ∧
      next = { rt := { rt with heap := next.rt.heap }, control := .code sc tail, frames := sFrames } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      MemRel reuse tables next.rt.heap mem am ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 2) =
        .inr ⟨replaceHeap store mem, .running ls (restProg ++ outer), wFrames⟩ := by
  obtain ⟨objVal, fits, hObj, hMod, hNextEq⟩ := source_setTag_step rfl step
  obtain ⟨restCode, hCompiledTail, hCodeEq⟩ := compileCode_setTag_inv compiled
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program (hCodeEq ▸ emitted)
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  obtain ⟨a, rfl⟩ := heapObj_word32_of_modifyCtor relObj hMod
  obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
  have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
      ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
    intro idx found'
    cases Option.some.inj (found'.symm.trans found1)
    simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
  obtain ⟨mem, invoke, cursor, postHeap⟩ := heap.setTag fits relObj hMod
  have done := exec_unary_void_call (op := .setTag tag) (hf := reuse.wrap (.setTag tag) (setTagFn tag))
    (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
    (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
    (rest := last ++ outer) (frames := wFrames)
    adapted resolved emitFirst ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans rfl) rfl rfl load1 ((Hosting.wrap_setTag heap relObj hMod).trans invoke) (fun _ => rfl)
  rw [List.append_assoc] at targetAt
  have hLater := atTime_compose_returnMachine targetAt done
  refine ⟨restCode, last, mem, hCompiledTail, emitLast, hCodeEq, hNextEq,
    persistentPreserved_modifyCtor_gen hMod, postHeap, ?_, hLater⟩
  intro reserve hCharge
  rw [cursor, heapBytes_modifyCtor (fun c c' ok => by cases ok; exact ⟨rfl, rfl, rfl⟩) hMod]
  exact hCharge

theorem del_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {time : Nat}
    {sc : Spec.Scope .bits32} {x : FVarId} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.del x tail), sFrames, rt⟩ = .inr next)
    (compiled : compileCode ctx (.del x tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (heap : MemRel reuse tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ restCode restProg mem,
      compileCode ctx tail = .ok restCode ∧
      instructions source fn labels restCode = .ok restProg ∧
      code = [.localGet x, .call (.runtime .delete)] ++ restCode ∧
      next = { rt := { rt with heap := next.rt.heap }, control := .code sc tail, frames := sFrames } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      MemRel reuse tables next.rt.heap mem am ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 2) =
        .inr ⟨replaceHeap store mem, .running ls (restProg ++ outer), wFrames⟩ := by
  obtain ⟨objVal, hObj, nonScalar, hDel, hNextEq⟩ := source_del_step rfl step
  obtain ⟨restCode, hCompiledTail, hCodeEq⟩ := compileCode_del_inv compiled
  obtain ⟨first, last, emitFirst, emitLast, rfl⟩ := split_program (hCodeEq ▸ emitted)
  obtain ⟨cObj, localObj, relObj⟩ := image.reads trivial hObj
  cases cObj with
  | word64 _ => cases relObj with | uint64 => exact False.elim (nonScalar _ rfl)
  | float32 _ => cases relObj with | float32 => exact False.elim (nonScalar _ rfl)
  | float64 _ => cases relObj with | float => exact False.elim (nonScalar _ rfl)
  | word32 a =>
      have objRel := relObj.toObjectRel nonScalar
      obtain ⟨idx1, found1, phys1⟩ := image.physical localObj
      have load1 : ∀ idx, findFVar? (fn.params.toList ++ fn.locals.toList) x = some idx →
          ls.get idx = some (.i32 (UInt32.ofNat a.value)) := by
        intro idx found'
        cases Option.some.inj (found'.symm.trans found1)
        simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys1
      obtain ⟨host, selected, mem, invoke, cursor, postHeap⟩ := heap.delete objRel hDel
      have done := exec_unary_void_call (op := .delete) (hf := host)
        (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
        (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
        (rest := last ++ outer) (frames := wFrames)
        adapted resolved emitFirst selected rfl rfl load1 invoke (fun _ => rfl)
      rw [List.append_assoc] at targetAt
      have hLater := atTime_compose_returnMachine targetAt done
      refine ⟨restCode, last, mem, hCompiledTail, emitLast, hCodeEq, hNextEq,
        persistentPreserved_del_gen hDel, postHeap, ?_, hLater⟩
      intro reserve hCharge
      rw [cursor, heapBytes_del hDel]
      exact hCharge

/-! ## 6. Direct Join-Point (`.jp` / `.jmp`) Lowering, Validation & Execution -/

theorem compileCode_jp_inv_gen {ctx : Fir.Wasm.Context} {d : LCNF.FunDecl .impure}
    {k : Spec.Code} {code : List Instruction}
    (ok : compileCode ctx (.jp d k) = .ok code) :
    ∃ entryCode bodyCode,
      compileCode { ctx with joins := (d.fvarId, d) :: ctx.joins } k = .ok entryCode ∧
      compileCode { ctx with joins := (d.fvarId, d) :: ctx.joins } d.value = .ok bodyCode ∧
      code = [.block d.fvarId entryCode] ++ bodyCode := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases hEntry : compileCodeCore { ctx with joins := (d.fvarId, d) :: ctx.joins } k with
  | none =>
      simp [hEntry, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
  | some rEntry =>
      cases rEntry with
      | error _ =>
          simp [hEntry, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          cases core
      | ok entryCode =>
          cases hBody : compileCodeCore { ctx with joins := (d.fvarId, d) :: ctx.joins } d.value with
          | none =>
              simp [hEntry, hBody, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          | some rBody =>
              cases rBody with
              | error _ =>
                  simp [hEntry, hBody, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
                  cases core
              | ok bodyCode =>
                  simp only [hEntry, hBody, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                    pure, ExceptT.pure] at core
                  have hEq := Except.ok.inj (Option.some.inj core)
                  exact ⟨entryCode, bodyCode,
                    finishCompileResult_eq_ok_iff.mpr hEntry,
                    finishCompileResult_eq_ok_iff.mpr hBody,
                    hEq.symm⟩

theorem compileCode_jmp_inv_gen {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array Spec.Arg}
    {code : List Instruction}
    (ok : compileCode ctx (.jmp j args) = .ok code) :
    compileJump ctx j args = .ok code := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only [liftCompileResult] at core
  exact Option.some.inj core

theorem check_jp_inv {g : Spec.Check.Context} {d : LCNF.FunDecl .impure} {k : Spec.Code}
    (checked : Spec.Check.code g (.jp d k) = .ok ()) :
    (∃ gBody, Spec.Check.code gBody d.value = .ok ()) ∧
    (∃ gK, Spec.Check.code gK k = .ok ()) := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨bodyCtx, _, checked⟩ := validator_bind_ok checked
  cases hC1 : Spec.Check.code bodyCtx d.value with
  | ok u =>
      cases u
      simp only [hC1, pure, Except.pure, Bind.bind, Except.bind] at checked
      exact ⟨⟨bodyCtx, hC1⟩, ⟨_, checked⟩⟩
  | error first =>
      simp only [hC1, Bind.bind, Except.bind] at checked
      by_cases hReset : Spec.Check.resetParams d.params = true
      · simp only [hReset, ↓reduceIte] at checked
        cases hPs : d.params.toList with
        | nil => simp [hPs, throw, throwThe, MonadExceptOf.throw] at checked
        | cons x ps1 =>
            cases ps1 with
            | nil => simp [hPs, throw, throwThe, MonadExceptOf.throw] at checked
            | cons b ps2 =>
                cases ps2 with
                | cons _ _ => simp [hPs, throw, throwThe, MonadExceptOf.throw] at checked
                | nil =>
                    simp only [hPs] at checked
                    cases hC2 : Spec.Check.code { bodyCtx with tokens := (b.fvarId, x.fvarId) :: bodyCtx.tokens } d.value with
                    | error _ => simp [hC2, throw, throwThe, MonadExceptOf.throw] at checked
                    | ok u =>
                        cases u
                        simp only [hC2, pure, Except.pure] at checked
                        exact ⟨⟨_, hC2⟩, ⟨_, checked⟩⟩
      · simp [hReset, throw, throwThe, MonadExceptOf.throw] at checked

/-- One-step `.jp d k` execution on `returnMachine`: enters `.block 0 0 entryProg`
and pushes `.label 0 [] (bodyProg ++ outer)` onto the label stack. -/
theorem jp_step_exec
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {d : LCNF.FunDecl .impure} {entryCode bodyCode : List Instruction}
    {prog outer : Wasm.Program}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {wFrames : List StructuredWasmFrame} {time : Nat}
    (hEmitted : instructions source fn labels ([.block d.fvarId entryCode] ++ bodyCode) = .ok prog)
    (hEmpty : ls.values = [])
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (prog ++ outer), wFrames⟩) :
    ∃ entryProg bodyProg,
      instructions source fn (some d.fvarId :: labels) entryCode = .ok entryProg ∧
      instructions source fn labels bodyCode = .ok bodyProg ∧
      atTime (returnMachine cache trap wm env) initial (time + 1) =
        .inr ⟨store, .running ls (entryProg ++ []),
          .label 0 [] (bodyProg ++ outer) :: wFrames⟩ := by
  obtain ⟨blkProg, bodyProg, hBlkEmit, hBodyEmit, rfl⟩ := split_program hEmitted
  simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at hBlkEmit
  cases hEntry : instructions source fn (some d.fvarId :: labels) entryCode with
  | error _ => simp [hEntry] at hBlkEmit
  | ok entryProg =>
      simp only [hEntry, Except.ok.injEq] at hBlkEmit
      subst blkProg
      refine ⟨entryProg, bodyProg, rfl, hBodyEmit, ?_⟩
      rw [atTime_succ, hAt]
      simp only [List.cons_append, List.nil_append, returnMachine,
        targetStepWithTerminal, hEmpty, List.drop_nil, List.append_nil]

/-- Unwind `depth` `.label` frames followed by the target `.label 0 [] targetProg`
on `.br depth` in `depth + 2` steps. -/
theorem br_unwind_labels
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {depth : Nat} {brRest targetProg : Wasm.Program}
    {skipLabels restFrames : List StructuredWasmFrame} {time : Nat}
    (hLen : skipLabels.length = depth)
    (hAll : AllLabels skipLabels)
    (hEmpty : ls.values = [])
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (.br depth :: brRest),
        skipLabels ++ (.label 0 [] targetProg :: restFrames)⟩) :
    atTime (returnMachine cache trap wm env) initial (time + depth + 2) =
      .inr ⟨store, .running ls targetProg, restFrames⟩ := by
  have hAtBr : atTime (returnMachine cache trap wm env) initial (time + 1) =
      .inr ⟨store, .breaking depth ls,
        skipLabels ++ (.label 0 [] targetProg :: restFrames)⟩ := by
    rw [atTime_succ, hAt]; rfl
  have hUnwind : ∀ (k : Nat) (sk : List StructuredWasmFrame) (t : Nat),
      sk.length = k → AllLabels sk →
      atTime (returnMachine cache trap wm env) initial t =
        .inr ⟨store, .breaking k ls, sk ++ (.label 0 [] targetProg :: restFrames)⟩ →
      atTime (returnMachine cache trap wm env) initial (t + k) =
        .inr ⟨store, .breaking 0 ls, .label 0 [] targetProg :: restFrames⟩ := by
    intro k
    induction k with
    | zero =>
        intro sk t hL _ hCur
        cases sk with
        | nil => simpa using hCur
        | cons _ _ => simp at hL
    | succ k' ih =>
        intro sk t hL hA hCur
        cases sk with
        | nil => simp at hL
        | cons f fs =>
            cases f with
            | label _ _ _ =>
                have hStep : atTime (returnMachine cache trap wm env) initial (t + 1) =
                    .inr ⟨store, .breaking k' ls, fs ++ (.label 0 [] targetProg :: restFrames)⟩ := by
                  rw [atTime_succ, hCur]; rfl
                have hDone := ih fs (t + 1) (by simpa using hL) hA hStep
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDone
            | _ => exact False.elim hA
  have hAtZero := hUnwind depth skipLabels (time + 1) hLen hAll hAtBr
  have hAtLand : atTime (returnMachine cache trap wm env) initial (time + 1 + depth + 1) =
      .inr ⟨store, .running ls targetProg, restFrames⟩ := by
    rw [atTime_succ, hAtZero]
    have hLsEq : { params := ls.params, locals := ls.locals, values := [] } = ls := by
      cases ls; simp only at hEmpty; subst hEmpty; rfl
    simp only [returnMachine, targetStepWithTerminal, hEmpty, List.take_nil, List.append_nil, hLsEq]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hAtLand

/-- Every instruction emitted as a jump argument by `compileJump` is either
`.i32Const _ 0`, `.localGet y`, or `.localGetObject y`. -/
inductive JumpArgInst : Fir.Wasm.Instruction → Prop where
  | constZero (k : AbiKind) (hI32 : k.valueType = .i32) : JumpArgInst (.i32Const k 0)
  | localGet (y : FVarId) : JumpArgInst (.localGet y)
  | localGetObject (y : FVarId) : JumpArgInst (.localGetObject y)

theorem checkInstructions_jumpArgs_push {ctx : CheckContext} {xs : List Instruction}
    (hArgs : ∀ i ∈ xs, JumpArgInst i) :
    ∀ (s : OperandStack) (f : Flow),
      checkInstructions ctx (some s) xs = .ok f →
      ∃ ks, ks.length = xs.length ∧ f.fallthrough = some (s ++ ks) := by
  induction xs with
  | nil =>
      intro s f hOk
      simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hOk
      subst f; exact ⟨[], rfl, by simp⟩
  | cons i is ih =>
      intro s f hOk
      have hHead := hArgs i (by simp)
      have hTail := ih (fun j hj => hArgs j (List.mem_cons_of_mem _ hj))
      obtain ⟨fi, fis, hFi, hFis, rfl⟩ := checkInstructions_cons_ok hOk
      have hFallI : ∃ k, fi.fallthrough = some (s ++ [k]) := by
        cases hHead with
        | constZero k hI32 =>
            simp only [checkInstruction, hI32] at hFi
            have hEq : (ValueType.i32 == ValueType.i32) = true := rfl
            simp only [hEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFi
            subst fi; exact ⟨k, rfl⟩
        | localGet y =>
            rw [symbolicValidatorLocalGet] at hFi
            cases hLk : ctx.localKind? y with
            | none => simp [hLk] at hFi
            | some k => simp only [hLk, Except.ok.injEq] at hFi; subst fi; exact ⟨k, rfl⟩
        | localGetObject y =>
            simp only [checkInstruction] at hFi
            cases hLk : ctx.localKind? y with
            | none => simp [hLk] at hFi
            | some k =>
                simp only [hLk] at hFi
                by_cases hTo : (k == .tobject) = true
                · simp only [hTo, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFi
                  subst fi; exact ⟨.object, rfl⟩
                · simp [hTo, throw, throwThe, MonadExceptOf.throw] at hFi
      obtain ⟨k, hFallK⟩ := hFallI
      rw [hFallK] at hFis
      obtain ⟨ks, hLen, hFallRest⟩ := hTail (s ++ [k]) fis hFis
      exact ⟨k :: ks, by simp [hLen], by simpa [List.append_assoc] using hFallRest⟩

/-- `scEnv` extends `jcEnv` if every lookup succeeding in `jcEnv` produces the
exact same value in `scEnv`. -/
def EnvExtends (jcEnv scEnv : Spec.Env .bits32) : Prop :=
  ∀ x v, jcEnv.lookup x = some v → scEnv.lookup x = some v

theorem EnvExtends.refl (env : Spec.Env .bits32) : EnvExtends env env :=
  fun _ _ h => h

theorem EnvExtends.trans {a b c : Spec.Env .bits32}
    (h1 : EnvExtends a b) (h2 : EnvExtends b c) : EnvExtends a c :=
  fun x v h => h2 x v (h1 x v h)

theorem EnvExtends.cons_fresh {env : Spec.Env .bits32} {y : FVarId} {w : Spec.Value .bits32}
    (hFresh : ∀ p ∈ env, p.1.name ≠ y.name) :
    EnvExtends env ((y, w) :: env) := by
  intro x v hLook
  have hMem : (x, v) ∈ env := by
    obtain ⟨l, r, hEq, _⟩ := List.lookup_eq_some_iff.mp hLook
    rw [hEq]; simp
  have hNe : x ≠ y := fun hEq => hFresh (x, v) hMem (by rw [hEq])
  simpa [List.lookup, beq_eq_false_iff_ne.mpr hNe] using hLook

def LocalImage.restrictEnv {am : AddrMap} {jcEnv : Spec.Env .bits32}
    {sc : Spec.Scope .bits32} {fn : Fir.Wasm.Function} {ls : Wasm.Locals}
    (hImg : LocalImage am sc (fun _ => True) fn ls)
    (hExt : EnvExtends jcEnv sc.env) :
    LocalImage am { env := jcEnv, result := sc.result } (fun _ => True) fn ls where
  locals := hImg.locals
  shape := hImg.shape
  reads := fun _ hGet => by
    have hLook := Spec.need_ok hGet
    exact hImg.reads trivial (by simp [Spec.Scope.get, Spec.need, hExt _ _ hLook])
  physical := hImg.physical

theorem KindSound.restrictEnv {locals : LocalKinds} {jcEnv : Spec.Env .bits32}
    {sc : Spec.Scope .bits32}
    (hKS : KindSound locals sc) (hExt : EnvExtends jcEnv sc.env) :
    KindSound locals { env := jcEnv, result := sc.result } := by
  intro x v k hGet hKind
  have hLook := Spec.need_ok hGet
  exact hKS (by simp [Spec.Scope.get, Spec.need, hExt _ _ hLook]) hKind

def LocalImage.env_equiv {am : AddrMap} {e1 e2 : Spec.Env .bits32}
    {resTy : Option ImpureType} {fn : Fir.Wasm.Function} {ls : Wasm.Locals}
    (hImg : LocalImage am { env := e1, result := resTy } (fun _ => True) fn ls)
    (hEq : ∀ x, e2.lookup x = e1.lookup x) :
    LocalImage am { env := e2, result := resTy } (fun _ => True) fn ls where
  locals := hImg.locals
  shape := hImg.shape
  reads := fun _ hGet => by
    have hLook := Spec.need_ok hGet
    rw [hEq] at hLook
    exact hImg.reads trivial (by simp [Spec.Scope.get, Spec.need, hLook])
  physical := hImg.physical

theorem KindSound.env_equiv {locals : LocalKinds} {e1 e2 : Spec.Env .bits32}
    {resTy : Option ImpureType}
    (hKS : KindSound locals { env := e1, result := resTy })
    (hEq : ∀ x, e2.lookup x = e1.lookup x) :
    KindSound locals { env := e2, result := resTy } := by
  intro x v k hGet hKind
  have hLook := Spec.need_ok hGet
  rw [hEq] at hLook
  exact hKS (by simp [Spec.Scope.get, Spec.need, hLook]) hKind

/-- Reverse `.localSet` chain pops a reversed stack of matching length,
updating `LocalImage` for `Spec.RC.pairs` (under duplicate-free parameter names). -/
theorem jmp_localSets_exec
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {am : AddrMap} {wFrames : List StructuredWasmFrame}
    (ps : List Spec.Param) (cs : List ConcreteValue) (bs : List (Spec.Value .bits32))
    (setProg rest : Wasm.Program)
    (baseEnv : Spec.Env .bits32) (resTy : Option ImpureType)
    (ls : Wasm.Locals) (below : List Wasm.Value) (time : Nat)
    (hNodup : (ps.map fun p => p.fvarId.name).Nodup)
    (hLenC : cs.length = ps.length) (hLenB : bs.length = ps.length)
    (hRel : List.Forall₂ (SpecValueRel am) cs bs)
    (hSetEmit : instructions source fn labels (ps.reverse.map fun p => .localSet p.fvarId) = .ok setProg)
    (hImg : LocalImage am { env := baseEnv, result := resTy } (fun _ => True) fn ls)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running
        { ls with values := (cs.map fun c => physicalOfLane c.toLaneValue).reverse ++ below }
        (setProg ++ rest), wFrames⟩) :
    ∃ out : Wasm.Locals,
      Nonempty (LocalImage am
        { env := (Spec.RC.pairs ps bs).reverse ++ baseEnv, result := resTy }
        (fun _ => True) fn out) ∧
      out.values = below ∧
      atTime (returnMachine cache trap wm env) initial (time + ps.length) =
        .inr ⟨store, .running out rest, wFrames⟩ := by
  induction ps generalizing cs bs setProg rest baseEnv ls below time with
  | nil =>
      cases cs with
      | cons _ _ => simp at hLenC
      | nil =>
          cases bs with
          | cons _ _ => simp at hLenB
          | nil =>
              simp only [List.reverse_nil, List.map_nil, instructions, pure, Except.pure,
                Except.ok.injEq] at hSetEmit
              subst setProg
              refine ⟨{ ls with values := below },
                ⟨{ locals := hImg.locals, shape := hImg.shape, reads := hImg.reads, physical := hImg.physical }⟩,
                rfl, by simpa using hAt⟩
  | cons p ps' ih =>
      have hNdC := List.nodup_cons.mp hNodup
      cases cs with
      | nil => simp at hLenC
      | cons c cs' =>
          cases bs with
          | nil => simp at hLenB
          | cons b bs' =>
              cases hRel with
              | cons hRelHead hRelTail =>
                  simp only [List.reverse_cons, List.map_append, List.map_singleton] at hSetEmit
                  obtain ⟨setRestProg, setLastProg, hSetRestEmit, hSetLastEmit, rfl⟩ :=
                    split_program hSetEmit
                  simp only [List.map_cons, List.reverse_cons, List.append_assoc,
                    List.singleton_append] at hAt
                  have hAtRest : atTime (returnMachine cache trap wm env) initial time =
                      .inr ⟨store, .running
                        { ls with values := (cs'.map fun c => physicalOfLane c.toLaneValue).reverse ++
                          (physicalOfLane c.toLaneValue :: below) }
                        (setRestProg ++ (setLastProg ++ rest)), wFrames⟩ := by
                    simpa [List.append_assoc] using hAt
                  obtain ⟨midLs, ⟨hMidImg⟩, hMidVals, hAtMid⟩ :=
                    ih cs' bs' setRestProg (setLastProg ++ rest) baseEnv ls
                      (physicalOfLane c.toLaneValue :: below) time
                      hNdC.2 (by simpa using hLenC) (by simpa using hLenB)
                      hRelTail hSetRestEmit hImg hAtRest
                  -- Now execute `setLastProg` (`.localSet pIdx`)
                  simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at hSetLastEmit
                  cases hSlot : findFVar? (fn.params.toList ++ fn.locals.toList) p.fvarId with
                  | none => simp [hSlot, throw, throwThe, MonadExceptOf.throw] at hSetLastEmit
                  | some pIdx =>
                      simp only [hSlot, Except.ok.injEq] at hSetLastEmit
                      subst setLastProg
                      have hValid : pIdx < midLs.params.length + midLs.locals.length := by
                        simpa [hMidImg.shape] using findFVar?_lt_length hSlot
                      obtain ⟨updated, hSetOk⟩ := locals_set?_exists (locals := midLs)
                        (value := physicalOfLane c.toLaneValue) hValid
                      have hExecSet : Wasm.execOne 1 wm store midLs (.localSet pIdx) env =
                          .Fallthrough store { updated with values := below } := by
                        simp only [Wasm.execOne.eq_def, hMidVals, hSetOk]
                      have hAtEnd : atTime (returnMachine cache trap wm env) initial
                          (time + ps'.length + 1) =
                          .inr ⟨store, .running { updated with values := below } rest, wFrames⟩ := by
                        rw [atTime_succ, hAtMid]
                        simp only [List.cons_append, List.nil_append, returnMachine,
                          targetStepWithTerminal, hostedAtomic, ↓reduceIte, hExecSet]
                      have hLens := locals_lengths_of_set? hSetOk
                      have hUpd : LocalUpdate midLs { updated with values := below } pIdx
                          (physicalOfLane c.toLaneValue) := by
                        have hU := localUpdate_of_set? hSetOk
                        exact ⟨hU.1, fun {j} hj => hU.2 hj⟩
                      let imgP := hMidImg.assign hSlot (.refl _) hRelHead hUpd hLens.1 hLens.2
                      have imgP' : LocalImage am
                          { env := (p.fvarId, b) :: ((Spec.RC.pairs ps' bs').reverse ++ baseEnv),
                            result := resTy } (fun _ => True) fn { updated with values := below } :=
                        { imgP with reads := fun _ get => imgP.reads (.inr trivial) get }
                      -- Since `p.fvarId.name ∉ ps'.map (·.fvarId.name)`, prepending `(p.fvarId, b)` at
                      -- the head has identical lookup to putting `(p.fvarId, b)` after `(pairs ps' bs').reverse`!
                      have hLookupEq : ∀ x,
                          ((Spec.RC.pairs (p :: ps') (b :: bs')).reverse ++ baseEnv).lookup x =
                          ((p.fvarId, b) :: ((Spec.RC.pairs ps' bs').reverse ++ baseEnv)).lookup x := by
                        intro x
                        have hPairsCons : ∀ (q : Spec.Param) (qs : List Spec.Param)
                            (v : Spec.Value .bits32) (vs : List (Spec.Value .bits32)),
                            Spec.RC.pairs (q :: qs) (v :: vs) = (q.fvarId, v) :: Spec.RC.pairs qs vs := by
                          intro _ _ _ _; rfl
                        have hNotIn : ∀ (qs : List Spec.Param) (vs : List (Spec.Value .bits32)),
                            p.fvarId.name ∉ qs.map (·.fvarId.name) →
                            (Spec.RC.pairs qs vs).reverse.lookup p.fvarId = none := by
                          intro qs
                          induction qs with
                          | nil => intro vs _; cases vs <;> simp [Spec.RC.pairs]
                          | cons q qs' ihQ =>
                              intro vs hNot
                              cases vs with
                              | nil => simp [Spec.RC.pairs]
                              | cons v vs' =>
                                  simp only [List.map_cons, List.mem_cons, not_or] at hNot
                                  rw [hPairsCons, List.reverse_cons, List.lookup_append]
                                  rw [ihQ vs' hNot.2]
                                  have hNe : p.fvarId ≠ q.fvarId := fun hEq => hNot.1 (by rw [hEq])
                                  simp [List.lookup, beq_eq_false_iff_ne.mpr hNe]
                        rw [hPairsCons, List.reverse_cons, List.append_assoc, List.singleton_append]
                        by_cases hEqX : x = p.fvarId
                        · subst x
                          rw [List.lookup_append, hNotIn ps' bs' hNdC.1]
                          simp [List.lookup]
                        · rw [List.lookup_append]
                          have hNe : (x == p.fvarId) = false := beq_eq_false_iff_ne.mpr hEqX
                          cases hL : (Spec.RC.pairs ps' bs').reverse.lookup x with
                          | some v =>
                              simp only [Option.some_or, List.lookup, hNe]
                              rw [List.lookup_append, hL]; rfl
                          | none =>
                              simp only [Option.none_or, List.lookup, hNe]
                              rw [List.lookup_append, hL]; rfl
                      refine ⟨{ updated with values := below },
                        ⟨imgP'.env_equiv hLookupEq⟩, rfl, ?_⟩
                      simpa [Nat.add_assoc] using hAtEnd

/-- Helper: compileJump emits `argCode ++ setCode ++ [.br j]` where every
instruction in `argCode` is a `JumpArgInst`, `argCode.length = decl.params.size`,
and symbolic validation puts `j ∈ flow.branches` while certifying every
parameter's `AbiKind` compatibility! -/
theorem checkInstructions_jmp_validated
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {checkLabels : List Fir.Wasm.LabelTarget}
    {j : FVarId} {ps : List Spec.Param} {argCode : List Instruction} {flow : Flow}
    (_hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hArgsInst : ∀ i ∈ argCode, JumpArgInst i)
    (hLen : argCode.length = ps.length)
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      (argCode ++ ps.reverse.map (fun p => .localSet p.fvarId) ++ [.br j]) = .ok flow) :
    j ∈ flow.branches := by
  let ctx := fnCheckContextWithLabels source fn checkLabels
  change checkInstructions ctx (some []) _ = .ok flow at hOk
  rw [checkInstructions_append] at hOk
  obtain ⟨fPre, hFPre, hOk⟩ := bind_success hOk
  obtain ⟨fBr, hFBr, hFlowEq⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hFlowEq
  rw [checkInstructions_append] at hFPre
  obtain ⟨fArgs, hFArgs, hFPre⟩ := bind_success hFPre
  obtain ⟨fSets, hFSets, hPreEq⟩ := bind_success hFPre
  simp only [pure, Except.pure, Except.ok.injEq] at hPreEq
  obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_jumpArgs_push hArgsInst [] fArgs hFArgs
  rw [hFallArgs, List.nil_append] at hFSets
  -- Show `ps.reverse.map .localSet` pops `ks` (of length `ps.length`) down to `some []`
  have hPopAll : ∀ (qs : List Spec.Param) (s : OperandStack) (f : Flow),
      s.length = qs.length →
      checkInstructions ctx (some s) (qs.reverse.map fun p => .localSet p.fvarId) = .ok f →
      f.fallthrough = some [] := by
    intro qs
    induction qs with
    | nil =>
        intro s f hL hC
        cases s with
        | cons _ _ => simp at hL
        | nil =>
            simp only [List.reverse_nil, List.map_nil, checkInstructions, pure, Except.pure,
              Except.ok.injEq] at hC
            subst f; rfl
    | cons q qs' ih =>
        intro s f hL hC
        simp only [List.reverse_cons, List.map_append, List.map_singleton] at hC
        rw [checkInstructions_append] at hC
        obtain ⟨fR, hFR, hC⟩ := bind_success hC
        obtain ⟨fLast, hFLast, hEq⟩ := bind_success hC
        simp only [pure, Except.pure, Except.ok.injEq] at hEq
        -- `s` has length `qs'.length + 1`; write `s = k0 :: s'`? Wait: pop pops from the END!
        -- Actually popKinds takes `s.take (s.length - 1)` on each `.localSet`!
        have hPopOne : ∀ (p : Spec.Param) (st : OperandStack) (f1 : Flow),
            0 < st.length →
            checkInstructions ctx (some st) [.localSet p.fvarId] = .ok f1 →
            f1.fallthrough = some (st.take (st.length - 1)) := by
          intro p st f1 hPos h1
          obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok h1
          simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hFb; subst fb
          rw [symbolicValidatorLocalSet] at hFa
          cases hLk : ctx.localKind? p.fvarId with
          | none => simp [hLk] at hFa
          | some kp =>
              simp only [hLk] at hFa
              cases hPop : popKinds ctx.function.name st [kp] with
              | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hFa
              | ok rem =>
                  have hRem : rem = st.take (st.length - 1) := by
                    unfold popKinds at hPop
                    have hNotLt : ¬ st.length < 1 := by omega
                    simp only [List.length_singleton, hNotLt, ↓reduceIte] at hPop
                    split at hPop
                    · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
                    · simp [throw, throwThe, MonadExceptOf.throw] at hPop
                  subst rem
                  simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
                    Functor.map, Except.map, Except.ok.injEq] at hFa
                  subst fa; rfl
        have hPopMany : ∀ (rs : List Spec.Param) (st : OperandStack) (fM : Flow),
            rs.length ≤ st.length →
            checkInstructions ctx (some st) (rs.map fun p => .localSet p.fvarId) = .ok fM →
            fM.fallthrough = some (st.take (st.length - rs.length)) := by
          intro rs
          induction rs with
          | nil =>
              intro st fM _ hM
              simp only [List.map_nil, checkInstructions, pure, Except.pure, Except.ok.injEq] at hM
              subst fM; simp
          | cons r rs' ihR =>
              intro st fM hLe hM
              simp only [List.map_cons] at hM
              obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok hM
              have hF1 := hPopOne r st { fallthrough := fa.fallthrough, branches := fa.branches }
                (by simp at hLe; omega) (by
                  simp [checkInstructions, hFa, Bind.bind, Except.bind, pure, Except.pure])
              rw [hF1] at hFb
              have hLenTake : (st.take (st.length - 1)).length = st.length - 1 := by simp
              have hEnd := ihR (st.take (st.length - 1)) fb (by simp at hLe; omega) hFb
              rw [hEnd, List.take_take, hLenTake]
              congr 2; simp only [List.length_cons]; omega
        have hEndR := hPopMany qs'.reverse s fR (by simp [hL]) hFR
        rw [hEndR] at hFLast
        have hLen1 : (s.take (s.length - qs'.reverse.length)).length = 1 := by
          simp [hL]
        have hEndL := hPopOne q (s.take (s.length - qs'.reverse.length)) fLast (by omega) hFLast
        rw [← hEq, hEndL, hLen1]; simp
  have hSetsFall := hPopAll ps ks fSets (hLenKs.trans hLen) hFSets
  have hPreFall : fPre.fallthrough = some [] := by rw [← hPreEq]; exact hSetsFall
  rw [hPreFall] at hFBr
  obtain ⟨f1, f2, hF1, hF2, rfl⟩ := checkInstructions_cons_ok hFBr
  simp only [checkInstruction] at hF1
  cases hLbl : ctx.findLabel? j with
  | none => simp [hLbl] at hF1
  | some target =>
      simp only [hLbl] at hF1
      cases hTS : target.stack? with
      | none =>
          simp only [hTS, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hF1
          cases hF1
      | some exp =>
          simp only [hTS] at hF1
          split at hF1
          · simp only [pure, Except.pure, Except.ok.injEq] at hF1
            subst f1
            rw [← hFlowEq]
            exact List.mem_append_right _ (List.mem_append_left _ (by simp))
          · simp [throw, throwThe, MonadExceptOf.throw] at hF1

private theorem leanCompatible_of_common {a b c : AbiKind}
    (h1 : a.leanCompatible b = true) (h2 : a.leanCompatible c = true) :
    b.leanCompatible c = true := by
  revert h1 h2
  cases a <;> cases b <;> cases c <;> decide

/-- Execute a complete compiled `.jmp j args` (argument loads + reverse
`.localSet`s + `.br depth`) on `returnMachine`, updating `LocalImage` and
`KindSound` for `Spec.bindParams jc.env jc.decl.params rawVals`! -/
theorem jmp_step_exec
    {_mod : Spec.Module} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ctx : Fir.Wasm.Context} {labels : LabelContext}
    {checkLabels : List Fir.Wasm.LabelTarget}
    {j : FVarId} {args : Array Spec.Arg} {jc : Spec.Join .bits32}
    {jmpCode : List Instruction} {jmpProg outer targetProg : Wasm.Program}
    {sc : Spec.Scope .bits32} {am : AddrMap} {ls : Wasm.Locals}
    {rawVals : Array (Spec.Value .bits32)} {nextEnv : Spec.Env .bits32}
    {depth : Nat} {skipLabels restFrames : List StructuredWasmFrame}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {time : Nat} {flow : Flow}
    (hFindCtx : findJoinPoint? ctx.joins j = some jc.decl)
    (hLocalKinds : ctx.localKinds = fn.params.toList ++ fn.locals.toList)
    (hNodupFn : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hNodupParams : (jc.decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (hJmpComp : compileJump ctx j args = .ok jmpCode)
    (hJmpEmit : instructions source fn labels jmpCode = .ok jmpProg)
    (hJmpCheck : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) jmpCode = .ok flow)
    (hFindLbl : findLabel? labels j = some depth)
    (hSkipLen : skipLabels.length = depth)
    (hSkipAll : AllLabels skipLabels)
    (hImage : LocalImage am sc (fun _ => True) fn ls)
    (hKS : KindSound (fn.params.toList ++ fn.locals.toList) sc)
    (hEnvExt : EnvExtends jc.env sc.env)
    (hEmpty : ls.values = [])
    (hRaw : args.mapM sc.arg = .ok rawVals)
    (hBind : Spec.bindParams jc.env jc.decl.params rawVals = .ok nextEnv)
    (hErased : ∀ (i : Nat) p a,
      jc.decl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → sc.arg a = .ok .erased)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (jmpProg ++ outer),
        skipLabels ++ (.label 0 [] targetProg :: restFrames)⟩) :
    ∃ out : Wasm.Locals,
      j ∈ flow.branches ∧
      Nonempty (LocalImage am { env := nextEnv, joins := jc.joins, result := sc.result }
        (fun _ => True) fn out) ∧
      out.values = [] ∧
      KindSound (fn.params.toList ++ fn.locals.toList)
        { env := nextEnv, joins := jc.joins, result := sc.result } ∧
      atTime (returnMachine cache trap wm env) initial
        (time + jc.decl.params.size + jc.decl.params.size + depth + 2) =
        .inr ⟨store, .running out targetProg, restFrames⟩ := by
  unfold compileJump at hJmpComp
  rw [hFindCtx] at hJmpComp
  dsimp only at hJmpComp
  have hMapList : args.toList.mapM sc.arg = .ok rawVals.toList := by
    rw [Array.mapM_eq_mapM_toList] at hRaw
    cases hL : args.toList.mapM sc.arg with
    | error _ => simp [hL] at hRaw
    | ok zs => simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hRaw; subst rawVals; simp
  have hSizeRaw : args.size = rawVals.size := by
    have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
        xs.mapM sc.arg = .ok ys → xs.length = ys.length := by
      intro xs; induction xs with
      | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
      | cons _ _ ih =>
          intro ys h; rw [List.mapM_cons] at h
          obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨vs, hVs, hEq⟩ := bind_success h
          simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst ys; simp [ih vs hVs]
    simpa using go args.toList rawVals.toList hMapList
  have hSizeParam : jc.decl.params.size = rawVals.size := (Spec.RC.bindParams_typed hBind).1
  have hSizeArgs : args.size = jc.decl.params.size := hSizeRaw.trans hSizeParam.symm
  simp only [bne_iff_ne, ne_eq, hSizeArgs, not_true_eq_false, ↓reduceIte] at hJmpComp
  obtain ⟨argCode, hFoldArgs, hJmpCodeEq⟩ := bind_success hJmpComp
  simp only [pure, Except.pure, Except.ok.injEq] at hJmpCodeEq
  subst jmpCode
  rw [← Array.foldlM_toList] at hFoldArgs
  rw [Fir.LeanIR.Spec.RC.bind_eq jc.env hSizeParam] at hBind
  -- Split `jmpProg` into `argProg`, `setProg`, `[.br depth]`
  obtain ⟨argSetProg, brProg, hArgSetEmit, hBrEmit, rfl⟩ := split_program hJmpEmit
  obtain ⟨argProg, setProg, hArgEmit, hSetEmit, rfl⟩ := split_program hArgSetEmit
  have hBrProgEq : brProg = [.br depth] := by
    simp [instructions, instruction, hFindLbl, Bind.bind, Except.bind, pure, Except.pure] at hBrEmit
    exact hBrEmit.symm
  subst brProg
  -- Step 1: evaluate arguments onto stack + collect `JumpArgInst` + `ValueMatchesKind`!
  let stepFn : List Instruction → Spec.Param × Spec.Arg → Except CompileError (List Instruction) :=
    fun (instructions : List Instruction) (pair : Spec.Param × Spec.Arg) => do
      let expected ← checkedJoinParamKind jc.decl pair.fst
      let (argument, actual) ←
        match pair.snd, expected with
        | .erased, .object => pure ([Instruction.i32Const AbiKind.object 0], AbiKind.object)
        | arg@(.fvar fvarId), .object =>
            let compiled@(_, actual) ← compileArg ctx arg
            if actual == AbiKind.tobject && guardedObjectJoinParam jc.decl pair.fst then
              pure ([Instruction.localGetObject fvarId], AbiKind.object)
            else
              pure compiled
        | arg, _ => compileArg ctx arg
      unless actual.leanCompatible expected do
        throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
      return instructions ++ argument
  have stepFn_ok : ∀ {acc out : List Instruction} {pr : Spec.Param × Spec.Arg},
      stepFn acc pr = .ok out →
      ∃ expected c1 actual,
        checkedJoinParamKind jc.decl pr.1 = .ok expected ∧
        (match pr.2, expected with
          | .erased, .object =>
              (Except.ok ([Instruction.i32Const AbiKind.object 0], AbiKind.object) :
                Except CompileError (List Instruction × AbiKind))
          | arg@(.fvar fvarId), .object =>
              compileArg ctx arg >>= fun compiled =>
                if compiled.2 == AbiKind.tobject && guardedObjectJoinParam jc.decl pr.1 then
                  Except.ok ([Instruction.localGetObject fvarId], AbiKind.object)
                else
                  Except.ok compiled
          | arg, _ => compileArg ctx arg) = Except.ok (c1, actual) ∧
        actual.leanCompatible expected = true ∧
        out = acc ++ c1 := by
    intro acc out ⟨p0, a0⟩ hS
    dsimp only [stepFn] at hS
    obtain ⟨expected, hExp, hS⟩ := bind_success hS
    have hRun : ∀ (c1 : List Instruction) (act : AbiKind),
        (if act.leanCompatible expected = true then (pure (acc ++ c1) : Except CompileError (List Instruction))
          else do
            throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
            pure (acc ++ c1)) = Except.ok out →
        act.leanCompatible expected = true ∧ out = acc ++ c1 := by
      intro c1 act hI
      by_cases hC : act.leanCompatible expected = true
      · simp only [hC, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hI
        exact ⟨hC, hI.symm⟩
      · simp [hC, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hI
    cases a0 with
    | type _ h => nomatch h
    | erased =>
        cases expected with
        | object =>
            simp only [pure, Except.pure, Bind.bind, Except.bind] at hS
            obtain ⟨hC, hO⟩ := hRun _ _ hS
            exact ⟨.object, _, _, hExp, rfl, hC, hO⟩
        | _ =>
            obtain ⟨⟨c1, act⟩, hCA, hS⟩ := bind_success hS
            obtain ⟨hC, hO⟩ := hRun c1 act hS
            exact ⟨_, c1, act, hExp, hCA, hC, hO⟩
    | fvar fvarId =>
        cases expected with
        | object =>
            obtain ⟨⟨c0, act0⟩, hCA, hS⟩ := bind_success hS
            by_cases hG : (act0 == AbiKind.tobject && guardedObjectJoinParam jc.decl p0) = true
            · simp only [hG, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hS
              obtain ⟨hC, hO⟩ := hRun _ _ hS
              refine ⟨.object, [Instruction.localGetObject fvarId], AbiKind.object, hExp, ?_, hC, hO⟩
              simp [hCA, hG, Bind.bind, Except.bind]
            · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hS
              obtain ⟨hC, hO⟩ := hRun c0 act0 hS
              refine ⟨.object, c0, act0, hExp, ?_, hC, hO⟩
              simp [hCA, hG, Bind.bind, Except.bind]
        | _ =>
            obtain ⟨⟨c1, act⟩, hCA, hS⟩ := bind_success hS
            obtain ⟨hC, hO⟩ := hRun c1 act hS
            exact ⟨_, c1, act, hExp, hCA, hC, hO⟩
  have stepFn_prefix : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction),
      prs.foldlM stepFn ac = .ok oc → ∃ suf, oc = ac ++ suf := by
    intro prs; induction prs with
    | nil => intro ac oc h; simp [pure, Except.pure] at h; subst oc; exact ⟨[], by simp⟩
    | cons pr prs' ihP =>
        intro ac oc h; rw [List.foldlM_cons] at h
        obtain ⟨m, hm, hr⟩ := bind_success h
        obtain ⟨_, c', _, _, _, _, rfl⟩ := stepFn_ok hm
        obtain ⟨suf, hSuf⟩ := ihP _ _ hr
        exact ⟨c' ++ suf, by simpa [List.append_assoc] using hSuf⟩
  have hEvalList : ∀ (ps : List Spec.Param) (as : List Spec.Arg) (rvs : List (Spec.Value .bits32))
      (accCode outCode : List Instruction) (accEnv : Spec.Env .bits32)
      (accCs : List ConcreteValue) (remProg : Wasm.Program) (curTime : Nat),
      ps.length = as.length → as.length = rvs.length →
      as.mapM sc.arg = .ok rvs →
      (ps.zip as).foldlM stepFn accCode = .ok outCode →
      (∃ remCode, outCode = accCode ++ remCode ∧ instructions source fn labels remCode = .ok remProg) →
      Fir.LeanIR.Spec.RC.bindList accEnv ps rvs = .ok nextEnv →
      (∀ (idx : Nat) p a, ps[idx]? = some p → as[idx]? = some a →
        ImpureType.ofExpr? p.type = some .erased → sc.arg a = .ok .erased) →
      atTime (returnMachine cache trap wm env) initial curTime =
        .inr ⟨store, .running { ls with values := (accCs.map fun c => physicalOfLane c.toLaneValue).reverse }
          (remProg ++ (setProg ++ ([.br depth] ++ outer))),
          skipLabels ++ (.label 0 [] targetProg :: restFrames)⟩ →
      ∃ (cs : List ConcreteValue) (bs : List (Spec.Value .bits32)) (remCode : List Instruction),
        outCode = accCode ++ remCode ∧
        remCode.length = ps.length ∧
        (∀ i ∈ remCode, JumpArgInst i) ∧
        cs.length = ps.length ∧ bs.length = ps.length ∧
        nextEnv = (Spec.RC.pairs ps bs).reverse ++ accEnv ∧
        List.Forall₂ (SpecValueRel am) cs bs ∧
        (∀ (idx : Nat) p b, ps[idx]? = some p → bs[idx]? = some b →
          ∃ expected, checkedJoinParamKind jc.decl p = .ok expected ∧ ValueMatchesKind expected b) ∧
        atTime (returnMachine cache trap wm env) initial (curTime + ps.length) =
          .inr ⟨store, .running
            { ls with values := ((accCs ++ cs).map fun c => physicalOfLane c.toLaneValue).reverse }
            (setProg ++ ([.br depth] ++ outer)),
            skipLabels ++ (.label 0 [] targetProg :: restFrames)⟩ := by
    intro ps
    induction ps with
    | nil =>
        intro as rvs accCode outCode accEnv accCs remProg curTime hL1 hL2 _ hFold hEmit hB _ hCur
        cases as with
        | cons _ _ => simp at hL1
        | nil =>
            cases rvs with
            | cons _ _ => simp at hL2
            | nil =>
                simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure,
                  Except.ok.injEq] at hFold
                subst outCode
                obtain ⟨remCode, hRemEq, hRemEmit⟩ := hEmit
                have hRemNil : remCode = [] := by
                  have hLenEq := congrArg List.length hRemEq
                  simp only [List.length_append, Nat.left_eq_add] at hLenEq
                  exact List.eq_nil_of_length_eq_zero hLenEq
                subst remCode
                simp only [instructions, pure, Except.pure, Except.ok.injEq] at hRemEmit
                subst remProg
                simp only [Fir.LeanIR.Spec.RC.bindList, Except.ok.injEq] at hB
                subst nextEnv
                exact ⟨[], [], [], by simp, rfl, by simp, rfl, rfl, by simp [Spec.RC.pairs], .nil,
                  fun _ _ _ h => by simp at h, by simpa using hCur⟩
    | cons p ps' ih =>
        intro as rvs accCode outCode accEnv accCs remProg curTime hL1 hL2 hMap hFold hEmit hB hEr hCur
        cases as with
        | nil => simp at hL1
        | cons a as' =>
            cases rvs with
            | nil => simp at hL2
            | cons rv rvs' =>
                rw [List.mapM_cons] at hMap
                obtain ⟨rv', hArgA, hMap⟩ := bind_success hMap
                obtain ⟨rvs'', hMapRest, hMapEq⟩ := bind_success hMap
                simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq] at hMapEq
                obtain ⟨rfl, rfl⟩ := hMapEq
                rw [List.zip_cons_cons, List.foldlM_cons] at hFold
                obtain ⟨mid, hMid, hFoldRest⟩ := bind_success hFold
                obtain ⟨expected, c1, actual, hExp, hArgC, hCompat, rfl⟩ := stepFn_ok hMid
                simp only [Fir.LeanIR.Spec.RC.bindList] at hB
                obtain ⟨tP, hNeedT, hB⟩ := bind_success hB
                obtain ⟨bv, hChkV, hBRest⟩ := bind_success hB
                have hTyP : ImpureType.ofExpr? p.type = some tP := by
                  unfold Spec.need at hNeedT; split at hNeedT <;> cases hNeedT; assumption
                have hNotVoid : tP ≠ .void := by
                  intro hV; subst hV
                  unfold checkedJoinParamKind checkedAbiKind Fir.Wasm.abiKind at hExp
                  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? p.type .void hTyP] at hExp
                  simp [Fir.Wasm.impureTypeToAbiKind?, throw, throwThe, MonadExceptOf.throw,
                    Bind.bind, Except.bind] at hExp
                have hValExpected : ValueMatchesKind expected bv := by
                  unfold checkedJoinParamKind checkedAbiKind Fir.Wasm.abiKind at hExp
                  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? p.type tP hTyP] at hExp
                  cases hAbi : Fir.Wasm.impureTypeToAbiKind? tP with
                  | none =>
                      simp [hAbi, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hExp
                  | some kT =>
                      simp only [hAbi, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hExp
                      have hValKT : ValueMatchesKind kT bv := by
                        unfold Spec.checkedValue at hChkV
                        split at hChkV
                        · rename_i hCond
                          obtain ⟨_, _, hChkV⟩ := bind_success hChkV; cases hChkV
                          cases tP with
                          | erased => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst kT; exact rfl
                          | void => exact False.elim (hNotVoid rfl)
                          | scalar s => cases s <;> cases hCond
                          | _ => cases hCond
                        · obtain ⟨_, hEns, hChkV⟩ := bind_success hChkV; cases hChkV
                          exact valueMatchesKind_of_matchesType hAbi (Spec.ensure_ok hEns)
                      by_cases hG : (kT == .tobject && guardedObjectJoinParam jc.decl p) = true
                      · simp only [hG, ↓reduceIte] at hExp; subst expected
                        have hKTo : kT = .tobject := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hG).1
                        subst kT; exact hValKT
                      · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hExp; subst expected
                        exact hValKT
                have hBvEq : bv = rv' := by
                  by_cases hIsEr : tP = .erased
                  · subst hIsEr
                    have hRvEr : rv' = .erased := Except.ok.inj (hArgA.symm.trans (hEr 0 p a rfl rfl hTyP))
                    subst rv'
                    unfold Spec.checkedValue at hChkV
                    have hFl : (ImpureType.erased == .erased || ImpureType.erased == .void) = true := rfl
                    simp only [hFl, ↓reduceIte] at hChkV
                    obtain ⟨_, _, hChkV⟩ := bind_success hChkV; cases hChkV; rfl
                  · have hUnm : (tP == .erased || tP == .void) = false := by
                      cases tP with
                      | erased => exact False.elim (hIsEr rfl)
                      | void => exact False.elim (hNotVoid rfl)
                      | scalar s => cases s <;> rfl
                      | _ => rfl
                    unfold Spec.checkedValue at hChkV
                    simp only [hUnm, Bool.false_eq_true, ↓reduceIte] at hChkV
                    obtain ⟨_, _, hChkV⟩ := bind_success hChkV; cases hChkV; rfl
                subst bv
                have hPrefix : ∃ tailCode, outCode = (accCode ++ c1) ++ tailCode :=
                  stepFn_prefix (ps'.zip as') (accCode ++ c1) outCode hFoldRest
                · obtain ⟨tailCode, hOutTail⟩ := hPrefix
                  obtain ⟨remCode, hRemEq, hRemEmit⟩ := hEmit
                  have hRemSplit : remCode = c1 ++ tailCode :=
                    List.append_cancel_left (by rw [← hRemEq, hOutTail, List.append_assoc])
                  rw [hRemSplit] at hRemEmit
                  obtain ⟨p1, tailProg, hEmit1, hEmitTail, rfl⟩ := split_program hRemEmit
                  rw [List.append_assoc] at hCur
                  -- Evaluate single jump arg `c1`
                  have hSingle : ∃ (c : ConcreteValue) (i1 : Instruction),
                      c1 = [i1] ∧ JumpArgInst i1 ∧ SpecValueRel am c rv' ∧
                      atTime (returnMachine cache trap wm env) initial (curTime + 1) =
                        .inr ⟨store, .running
                          { ls with values := physicalOfLane c.toLaneValue ::
                              (accCs.map fun c => physicalOfLane c.toLaneValue).reverse }
                          (tailProg ++ (setProg ++ ([.br depth] ++ outer))),
                          skipLabels ++ (.label 0 [] targetProg :: restFrames)⟩ := by
                    cases a with
                    | type _ h => nomatch h
                    | erased =>
                        simp only [Spec.Scope.arg, Except.ok.injEq] at hArgA; subst rv'
                        have hC1 : (c1 = [.i32Const .object 0] ∧ JumpArgInst (.i32Const .object 0)) ∨
                            (c1 = [.i32Const .erased 0] ∧ JumpArgInst (.i32Const .erased 0)) := by
                          cases expected with
                          | object =>
                              cases hArgC; exact .inl ⟨rfl, .constZero .object rfl⟩
                          | _ =>
                              simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hArgC
                              exact .inr ⟨hArgC.1.symm, .constZero .erased rfl⟩
                        rcases hC1 with ⟨rfl, hJA⟩ | ⟨rfl, hJA⟩
                        · simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure,
                            Except.ok.injEq] at hEmit1; subst p1
                          refine ⟨.word32 Word32.zero, .i32Const .object 0, rfl, hJA, .erased, ?_⟩
                          rw [atTime_succ, hCur]
                          simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def,
                            ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
                        · simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure,
                            Except.ok.injEq] at hEmit1; subst p1
                          refine ⟨.word32 Word32.zero, .i32Const .erased 0, rfl, hJA, .erased, ?_⟩
                          rw [atTime_succ, hCur]
                          simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def,
                            ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
                    | fvar y =>
                        obtain ⟨c, hLoc, hRelC⟩ := hImage.reads trivial hArgA
                        obtain ⟨yIdx, hSlotY, hPhysY⟩ := hImage.physical hLoc
                        have hC1 : (c1 = [.localGet y] ∧ JumpArgInst (.localGet y)) ∨
                            (c1 = [.localGetObject y] ∧ JumpArgInst (.localGetObject y)) := by
                          cases expected with
                          | object =>
                              obtain ⟨⟨argC, actK⟩, hCA, hArgC⟩ := bind_success hArgC
                              rcases compileArg_shape hCA with ⟨hBad, _, _⟩ | ⟨y', hYEq, rfl, _⟩
                              · cases hBad
                              · cases hYEq
                                split at hArgC
                                · simp only [Except.ok.injEq, Prod.mk.injEq] at hArgC
                                  exact .inr ⟨hArgC.1.symm, .localGetObject y⟩
                                · simp only [Except.ok.injEq, Prod.mk.injEq] at hArgC
                                  exact .inl ⟨hArgC.1.symm, .localGet y⟩
                          | _ =>
                              rcases compileArg_shape hArgC with ⟨hBad, _, _⟩ | ⟨y', hYEq, rfl, _⟩
                              · cases hBad
                              · cases hYEq; exact .inl ⟨rfl, .localGet y⟩
                        rcases hC1 with ⟨rfl, hJA⟩ | ⟨rfl, hJA⟩
                        · simp only [instructions, instruction, hSlotY, Bind.bind, Except.bind,
                            pure, Except.pure, Except.ok.injEq] at hEmit1; subst p1
                          have hExec : Wasm.execOne 1 wm store
                              { ls with values := (accCs.map fun c => physicalOfLane c.toLaneValue).reverse }
                              (.localGet yIdx) env =
                              .Fallthrough store { ls with values := physicalOfLane c.toLaneValue ::
                                (accCs.map fun c => physicalOfLane c.toLaneValue).reverse } := by
                            simp only [Wasm.execOne.eq_def, show ({ ls with values :=
                              (accCs.map fun c => physicalOfLane c.toLaneValue).reverse } : Wasm.Locals).get yIdx =
                              some (physicalOfLane c.toLaneValue) from hPhysY]
                          refine ⟨c, .localGet y, rfl, hJA, hRelC, ?_⟩
                          rw [atTime_succ, hCur]
                          simp only [List.cons_append, List.nil_append, returnMachine,
                            targetStepWithTerminal, hostedAtomic, ↓reduceIte, hExec]
                        · simp only [instructions, instruction, hSlotY, Bind.bind, Except.bind,
                            pure, Except.pure, Except.ok.injEq] at hEmit1; subst p1
                          have hExec : Wasm.execOne 1 wm store
                              { ls with values := (accCs.map fun c => physicalOfLane c.toLaneValue).reverse }
                              (.localGet yIdx) env =
                              .Fallthrough store { ls with values := physicalOfLane c.toLaneValue ::
                                (accCs.map fun c => physicalOfLane c.toLaneValue).reverse } := by
                            simp only [Wasm.execOne.eq_def, show ({ ls with values :=
                              (accCs.map fun c => physicalOfLane c.toLaneValue).reverse } : Wasm.Locals).get yIdx =
                              some (physicalOfLane c.toLaneValue) from hPhysY]
                          refine ⟨c, .localGetObject y, rfl, hJA, hRelC, ?_⟩
                          rw [atTime_succ, hCur]
                          simp only [List.cons_append, List.nil_append, returnMachine,
                            targetStepWithTerminal, hostedAtomic, ↓reduceIte, hExec]
                  obtain ⟨c, i1, rfl, hJA1, hRelC, hAfter1⟩ := hSingle
                  have hStack1 : physicalOfLane c.toLaneValue ::
                      (accCs.map fun c => physicalOfLane c.toLaneValue).reverse =
                      ((accCs ++ [c]).map fun c => physicalOfLane c.toLaneValue).reverse := by
                    simp [List.map_append, List.reverse_append]
                  rw [hStack1] at hAfter1
                  obtain ⟨cs', bs', tailCode', hOutEq', hLenTail, hJATail, hLCs', hLBs',
                    hEnvEq', hF2', hKSTail, hEnd⟩ :=
                    ih as' rvs'' (accCode ++ [i1]) outCode ((p.fvarId, rv') :: accEnv)
                      (accCs ++ [c]) tailProg (curTime + 1)
                      (by simpa using hL1) (by simpa using hL2) hMapRest hFoldRest
                      ⟨tailCode, hOutTail, hEmitTail⟩ hBRest
                      (fun idx p' a' hp ha => hEr (idx + 1) p' a' hp ha) hAfter1
                  refine ⟨c :: cs', rv' :: bs', i1 :: tailCode',
                    by simpa [List.append_assoc] using hOutEq',
                    by simp [hLenTail],
                    fun i hi => by
                      rcases List.mem_cons.mp hi with rfl | hT
                      · exact hJA1
                      · exact hJATail i hT,
                    by simp [hLCs'], by simp [hLBs'],
                    by rw [hEnvEq']; simp [Spec.RC.pairs, List.reverse_cons, List.append_assoc],
                    .cons hRelC hF2', ?_,
                    by simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hEnd⟩
                  intro idx q b hq hb
                  cases idx with
                  | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hb
                      subst q; subst b; exact ⟨expected, hExp, hValExpected⟩
                  | succ idx' => exact hKSTail idx' q b hq hb
  have hLsEq : { ls with values := (([] : List ConcreteValue).map
      fun c => physicalOfLane c.toLaneValue).reverse } = ls := by
    cases ls; simp only at hEmpty; subst hEmpty; rfl
  have hAt0 : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running { ls with values := (([] : List ConcreteValue).map
        fun c => physicalOfLane c.toLaneValue).reverse }
        (argProg ++ (setProg ++ ([.br depth] ++ outer))),
        skipLabels ++ (.label 0 [] targetProg :: restFrames)⟩ := by
    rw [hLsEq]; simpa [List.append_assoc] using hAt
  have hFoldArgs' : (jc.decl.params.toList.zip args.toList).foldlM stepFn [] = .ok argCode := by
    rw [Array.toList_zip] at hFoldArgs
    exact hFoldArgs
  obtain ⟨cs, bs, remCode, hArgEq, hRemLen, hJAAll, hLCs, hLBs, hEnvEq, hF2, hKSParams, hAfterArgs⟩ :=
    hEvalList jc.decl.params.toList args.toList rawVals.toList [] argCode jc.env [] argProg time
      (by simpa using hSizeArgs.symm) (by simpa using hSizeRaw) hMapList hFoldArgs'
      ⟨argCode, by simp, hArgEmit⟩ hBind
      (fun idx p a hp ha => hErased idx p a (by simpa using hp) (by simpa using ha)) hAt0
  simp only [List.nil_append] at hArgEq; subst remCode
  -- Validation certifies `j ∈ flow.branches`!
  have hJInBranches : j ∈ flow.branches :=
    checkInstructions_jmp_validated hNodupFn hJAAll hRemLen hJmpCheck
  -- Step 2: execute reverse `.localSet`s!
  have hJcImg : LocalImage am { env := jc.env, result := sc.result } (fun _ => True) fn ls :=
    hImage.restrictEnv hEnvExt
  obtain ⟨out, ⟨hOutImg⟩, hOutVals, hAfterSets⟩ :=
    jmp_localSets_exec jc.decl.params.toList cs bs setProg ([.br depth] ++ outer)
      jc.env sc.result ls [] (time + jc.decl.params.size)
      hNodupParams hLCs hLBs hF2 hSetEmit hJcImg (by simpa using hAfterArgs)
  -- Step 3: execute `.br depth`!
  have hAfterBr := br_unwind_labels hSkipLen hSkipAll hOutVals (by simpa using hAfterSets)
  -- Step 4: establish `KindSound` for `{ env := nextEnv, joins := jc.joins, result := sc.result }`
  have hJcKS : KindSound (fn.params.toList ++ fn.locals.toList)
      { env := jc.env, result := sc.result } := hKS.restrictEnv hEnvExt
  -- Extract per-param `expected.leanCompatible ky`? Wait: we know from `hJmpCheck` that
  -- `argCode ++ ps.reverse.map .localSet` pops each arg into `p.fvarId`!
  -- Even simpler: check directly for `x ∈ nextEnv`: either `x` is in `pairs ps bs` or in `jc.env`!
  have hNextKS : KindSound (fn.params.toList ++ fn.locals.toList)
      { env := nextEnv, joins := jc.joins, result := sc.result } := by
    intro x v k hGet hKind
    have hLook := Spec.need_ok hGet
    dsimp only at hLook
    rw [hEnvEq, List.lookup_append] at hLook
    cases hP : (Spec.RC.pairs jc.decl.params.toList bs).reverse.lookup x with
    | none =>
        rw [hP, Option.none_or] at hLook
        exact hJcKS (by simp [Spec.Scope.get, Spec.need, hLook]) hKind
    | some w =>
        rw [hP] at hLook
        cases Option.some.inj hLook
        have hMem : (x, v) ∈ Spec.RC.pairs jc.decl.params.toList bs := by
          obtain ⟨l, r, hEq, _⟩ := List.lookup_eq_some_iff.mp hP
          rw [← List.mem_reverse, hEq]; simp
        have hIdxOfMem : ∀ (qs : List Spec.Param) (vs : List (Spec.Value .bits32)),
            qs.length = vs.length → (x, v) ∈ Spec.RC.pairs qs vs →
            ∃ (idx : Nat) (q : Spec.Param), qs[idx]? = some q ∧ vs[idx]? = some v ∧ q.fvarId = x := by
          intro qs; induction qs with
          | nil => intro vs _ hM; cases vs <;> simp [Spec.RC.pairs] at hM
          | cons q qs' ihQ =>
              intro vs hL hM
              cases vs with
              | nil => simp at hL
              | cons v0 vs' =>
                  have hPC : Spec.RC.pairs (q :: qs') (v0 :: vs') = (q.fvarId, v0) :: Spec.RC.pairs qs' vs' := rfl
                  rw [hPC, List.mem_cons] at hM
                  rcases hM with hHead | hTail
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hHead
                    exact ⟨0, q, rfl, rfl, rfl⟩
                  · obtain ⟨idx, q', h1, h2, h3⟩ := ihQ vs' (by simpa using hL) hTail
                    exact ⟨idx + 1, q', h1, h2, h3⟩
        obtain ⟨idx, p, hAtP, hAtB, hPFvar⟩ := hIdxOfMem jc.decl.params.toList bs hLBs.symm hMem
        obtain ⟨expected, hExp, hValExp⟩ := hKSParams idx p v hAtP hAtB
        -- Show `expected.leanCompatible k = true` using `hJmpCheck`?
        -- Even cleaner: for `p`, `expected = checkedJoinParamKind jc.decl p`,
        -- and `hValExp : ValueMatchesKind expected v`, while `hBind` checked `v.matchesType tP`
        -- or `v = .erased`! Wait: how does `k = findLocalKind? locals p.fvarId` relate to `expected`?
        -- Extract from `hJmpCheck`! In `hJmpCheck`, `argCode` pushes `actuals` (with `actuals[idx].leanCompatible expected`),
        -- and `ps.reverse.map .localSet` pops `actuals[idx]` into `p.fvarId` (requiring `actuals[idx].leanCompatible k`)!
        -- Wait: `leanCompatible` is an equivalence relation! Let's check!
        -- Wait: is `k1.leanCompatible k2` symmetric and transitive?
        -- Let's check all `AbiKind`s: `object/tagged/tobject` are all mutually leanCompatible,
        -- every other kind is ONLY leanCompatible with itself!
        -- So `actual.leanCompatible expected` ∧ `actual.leanCompatible k` → `expected.leanCompatible k`!
        have hSymmTrans : ∀ {a b c : AbiKind},
            a.leanCompatible b = true → a.leanCompatible c = true → b.leanCompatible c = true :=
          leanCompatible_of_common
        -- Extract `actuals` pushed by `argCode` (with `actuals[idx].leanCompatible expected`)
        -- and popped by `ps.reverse.map .localSet` (with `actuals[idx].leanCompatible k`)!
        let checkCtx := fnCheckContextWithLabels source fn checkLabels
        have hJmpCheck' : checkInstructions checkCtx (some [])
            (argCode ++ jc.decl.params.toList.reverse.map (fun p => .localSet p.fvarId) ++ [.br j]) = .ok flow :=
          hJmpCheck
        rw [checkInstructions_append] at hJmpCheck'
        obtain ⟨fPre, hFPre, _⟩ := bind_success hJmpCheck'
        rw [checkInstructions_append] at hFPre
        obtain ⟨fArgs, hFArgs, hFPre⟩ := bind_success hFPre
        obtain ⟨fSets, hFSets, _⟩ := bind_success hFPre
        have hArgCompat : ∀ (qs : List Spec.Param) (as : List Spec.Arg) (ac oc rem : List Instruction)
            (s : OperandStack) (f : Flow),
            qs.length = as.length →
            (qs.zip as).foldlM stepFn ac = .ok oc →
            oc = ac ++ rem →
            checkInstructions checkCtx (some s) rem = .ok f →
            ∃ actuals, actuals.length = qs.length ∧ f.fallthrough = some (s ++ actuals) ∧
              ∀ (j' : Nat) q act, qs[j']? = some q → actuals[j']? = some act →
                ∃ exp', checkedJoinParamKind jc.decl q = .ok exp' ∧ act.leanCompatible exp' = true := by
          intro qs
          induction qs with
          | nil =>
              intro as ac oc rem s f hLen hFold hRem hChk
              cases as with
              | cons _ _ => simp at hLen
              | nil =>
                  simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hFold
                  cases hFold
                  have hNil : rem = [] := by
                    have := congrArg List.length hRem; simp at this; exact this
                  subst rem
                  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hChk
                  subst f; exact ⟨[], rfl, by simp, fun _ _ _ h => by simp at h⟩
          | cons q qs' ihQ =>
              intro as ac oc rem s f hLen hFold hRem hChk
              cases as with
              | nil => simp at hLen
              | cons a' as' =>
                  rw [List.zip_cons_cons, List.foldlM_cons] at hFold
                  obtain ⟨mid, hMid, hFoldRest⟩ := bind_success hFold
                  obtain ⟨expQ, c1, actQ, hExpQ, hArgC, hCompat, rfl⟩ := stepFn_ok hMid
                  have hPrefix : ∃ tailCode, oc = (ac ++ c1) ++ tailCode :=
                    stepFn_prefix (qs'.zip as') (ac ++ c1) oc hFoldRest
                  · obtain ⟨tailCode, hOutTail⟩ := hPrefix
                    have hRemSplit : rem = c1 ++ tailCode :=
                      List.append_cancel_left (by rw [← hRem, hOutTail, List.append_assoc])
                    rw [hRemSplit, checkInstructions_append] at hChk
                    obtain ⟨f1, hF1, hChk⟩ := bind_success hChk
                    obtain ⟨fTail, hFTail, hFEq⟩ := bind_success hChk
                    simp only [pure, Except.pure, Except.ok.injEq] at hFEq
                    have hF1Fall : f1.fallthrough = some (s ++ [actQ]) := by
                      cases a' with
                      | type _ h => nomatch h
                      | erased =>
                          cases expQ with
                          | object =>
                              cases hArgC
                              obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok hF1
                              simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hFb; subst fb
                              have hVT : (AbiKind.object.valueType == ValueType.i32) = true := rfl
                              simp only [checkInstruction, hVT, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFa
                              subst fa; rfl
                          | _ =>
                              simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hArgC
                              obtain ⟨rfl, rfl⟩ := hArgC
                              obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok hF1
                              simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hFb; subst fb
                              have hVT : (AbiKind.erased.valueType == ValueType.i32) = true := rfl
                              simp only [checkInstruction, hVT, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFa
                              subst fa; rfl
                      | fvar y =>
                          have hLkEq : checkCtx.localKind? y = findLocalKind? ctx.localKinds y := by
                            rw [hLocalKinds]; exact fnCheckContextWithLabels_localKind?_eq hNodupFn y
                          cases expQ with
                          | object =>
                              obtain ⟨⟨argC, actK⟩, hCA, hArgC⟩ := bind_success hArgC
                              rcases compileArg_shape hCA with ⟨hBad, _, _⟩ | ⟨y', hYEq, rfl, hFindY⟩
                              · cases hBad
                              · cases hYEq
                                split at hArgC
                                · rename_i hCond
                                  simp only [Except.ok.injEq, Prod.mk.injEq] at hArgC
                                  obtain ⟨rfl, rfl⟩ := hArgC
                                  obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok hF1
                                  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hFb; subst fb
                                  have hIsTo : actK = .tobject := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hCond).1
                                  simp only [checkInstruction, hLkEq, hFindY, hIsTo, beq_self_eq_true,
                                    ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFa
                                  subst fa; rfl
                                · simp only [Except.ok.injEq, Prod.mk.injEq] at hArgC
                                  obtain ⟨rfl, rfl⟩ := hArgC
                                  obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok hF1
                                  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hFb; subst fb
                                  rw [symbolicValidatorLocalGet, hLkEq, hFindY] at hFa
                                  cases hFa; rfl
                          | _ =>
                              rcases compileArg_shape hArgC with ⟨hBad, _, _⟩ | ⟨y', hYEq, rfl, hFindY⟩
                              · cases hBad
                              · cases hYEq
                                obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok hF1
                                simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hFb; subst fb
                                rw [symbolicValidatorLocalGet, hLkEq, hFindY] at hFa
                                cases hFa; rfl
                    rw [hF1Fall] at hFTail
                    obtain ⟨acts', hLenA', hFallA', hRestCompat⟩ :=
                      ihQ as' (ac ++ c1) oc tailCode (s ++ [actQ]) fTail (by simpa using hLen)
                        hFoldRest hOutTail hFTail
                    refine ⟨actQ :: acts', by simp [hLenA'], by rw [← hFEq]; simpa [List.append_assoc] using hFallA', ?_⟩
                    intro j' q' act' hq' hact'
                    cases j' with
                    | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq' hact'
                        subst q'; subst act'; exact ⟨expQ, hExpQ, hCompat⟩
                    | succ j'' => exact hRestCompat j'' q' act' hq' hact'
        obtain ⟨actuals, hLenActuals, hFallArgs, hActualsExp⟩ :=
          hArgCompat jc.decl.params.toList args.toList [] argCode argCode [] fArgs
            (by simpa using hSizeArgs.symm) hFoldArgs' (by simp) hFArgs
        rw [hFallArgs, List.nil_append] at hFSets
        have hPopCompat : ∀ (qs : List Spec.Param) (acts : OperandStack) (f : Flow),
            acts.length = qs.length →
            checkInstructions checkCtx (some acts) (qs.reverse.map fun q => .localSet q.fvarId) = .ok f →
            ∀ (j' : Nat) q act kq, qs[j']? = some q → acts[j']? = some act →
              findLocalKind? (fn.params.toList ++ fn.locals.toList) q.fvarId = some kq →
              act.leanCompatible kq = true := by
          intro qs
          induction qs with
          | nil => intro _ _ _ _ _ _ _ _ h; simp at h
          | cons q qs' ihQ =>
              intro acts f hL hC
              cases acts with
              | nil => simp at hL
              | cons act0 acts' =>
                  simp only [List.reverse_cons, List.map_append, List.map_singleton] at hC
                  rw [checkInstructions_append] at hC
                  obtain ⟨fR, hFR, hC⟩ := bind_success hC
                  obtain ⟨fLast, hFLast, _⟩ := bind_success hC
                  -- Popping `qs'.reverse` from `act0 :: acts'` behaves identically on `acts'`!
                  have hShiftPop : ∀ (rs : List Spec.Param) (pre st : OperandStack) (fM : Flow),
                      rs.length = st.length →
                      checkInstructions checkCtx (some (pre ++ st)) (rs.map fun r => .localSet r.fvarId) = .ok fM →
                      ∃ fM', checkInstructions checkCtx (some st) (rs.map fun r => .localSet r.fvarId) = .ok fM' ∧
                        fM.fallthrough = some pre := by
                    intro rs
                    induction rs with
                    | nil =>
                        intro pre st fM hLen hM
                        cases st with
                        | cons _ _ => simp at hLen
                        | nil =>
                            simp only [List.map_nil, checkInstructions, pure, Except.pure,
                              Except.ok.injEq] at hM
                            subst fM; exact ⟨{ fallthrough := some [] }, rfl, by simp⟩
                    | cons r rs' ihR =>
                        intro pre st fM hLen hM
                        simp only [List.map_cons] at hM
                        obtain ⟨fa, fb, hFa, hFb, rfl⟩ := checkInstructions_cons_ok hM
                        rw [symbolicValidatorLocalSet] at hFa
                        cases hLk : checkCtx.localKind? r.fvarId with
                        | none => simp [hLk] at hFa
                        | some kr =>
                            simp only [hLk] at hFa
                            cases hPop : popKinds checkCtx.function.name (pre ++ st) [kr] with
                            | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hFa
                            | ok rem =>
                                have hStPos : 0 < st.length := by simp at hLen; omega
                                have hStNe : st ≠ [] := List.ne_nil_of_length_pos hStPos
                                have hRevNe : st.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hStNe
                                obtain ⟨stLast, stInitRev, hRevEq⟩ := List.ne_nil_iff_exists_cons.mp hRevNe
                                let stInit := stInitRev.reverse
                                have hStEq : st = stInit ++ [stLast] := by
                                  rw [← List.reverse_reverse st, hRevEq, List.reverse_cons]
                                rw [hStEq] at hFa hPop hLen ⊢
                                have hPopSplit : rem = pre ++ stInit ∧ stLast.leanCompatible kr = true := by
                                  unfold popKinds at hPop
                                  have hNotLt : ¬ (pre ++ (stInit ++ [stLast])).length < 1 := by simp
                                  simp only [List.length_singleton, hNotLt, ↓reduceIte] at hPop
                                  have hTakeE : (pre ++ (stInit ++ [stLast])).take
                                      ((pre ++ (stInit ++ [stLast])).length - 1) = pre ++ stInit := by
                                    rw [← List.append_assoc, List.length_append, List.length_singleton,
                                      Nat.add_sub_cancel, List.take_left]
                                  have hDropE : (pre ++ (stInit ++ [stLast])).drop
                                      ((pre ++ (stInit ++ [stLast])).length - 1) = [stLast] := by
                                    rw [← List.append_assoc, List.length_append, List.length_singleton,
                                      Nat.add_sub_cancel, List.drop_left]
                                  rw [hTakeE, hDropE] at hPop
                                  by_cases hSM : stackMatches [stLast] [kr] = true
                                  · simp only [hSM, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPop
                                    exact ⟨hPop.symm, by simpa [stackMatches] using hSM⟩
                                  · simp [hSM, throw, throwThe, MonadExceptOf.throw] at hPop
                                obtain ⟨rfl, hCompatL⟩ := hPopSplit
                                simp only [hPop, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
                                  Functor.map, Except.map, Except.ok.injEq] at hFa
                                subst fa
                                obtain ⟨fM', hFM', hFall⟩ := ihR pre stInit fb (by simp at hLen; omega) hFb
                                have hPopSt : popKinds checkCtx.function.name (stInit ++ [stLast]) [kr] = .ok stInit := by
                                  unfold popKinds
                                  simp [stackMatches, hCompatL, pure, Except.pure]
                                refine ⟨{ fallthrough := fM'.fallthrough, branches := fM'.branches }, ?_, hFall⟩
                                simp [checkInstructions, symbolicValidatorLocalSet, hLk, hPopSt, hFM',
                                  Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
                  obtain ⟨fR', hFR', hFallR⟩ :=
                    hShiftPop qs'.reverse [act0] acts' fR (by simp at hL ⊢; omega) (by simpa using hFR)
                  rw [hFallR] at hFLast
                  intro j' q' act' kq hq' hact' hkq
                  cases j' with
                  | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq' hact'
                      subst q'; subst act'
                      obtain ⟨fa, _, hFa, _, _⟩ := checkInstructions_cons_ok hFLast
                      rw [symbolicValidatorLocalSet] at hFa
                      have hLkQ : checkCtx.localKind? q.fvarId = some kq := by
                        rw [fnCheckContextWithLabels_localKind?_eq hNodupFn]; exact hkq
                      rw [hLkQ] at hFa
                      cases hPop : popKinds checkCtx.function.name [act0] [kq] with
                      | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at hFa
                      | ok _ =>
                          unfold popKinds at hPop
                          simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceIte,
                            Nat.sub_self, List.drop_zero] at hPop
                          by_cases hM : stackMatches [act0] [kq] = true
                          · simpa [stackMatches] using hM
                          · simp [hM, throw, throwThe, MonadExceptOf.throw] at hPop
                  | succ j'' =>
                      exact ihQ acts' fR' (by simpa using hL) hFR' j'' q' act' kq hq' hact' hkq
        have hIdxLt : idx < actuals.length := by
          rw [hLenActuals]; exact (List.getElem?_eq_some_iff.mp hAtP).1
        let act := actuals[idx]'hIdxLt
        have hAtAct : actuals[idx]? = some act := List.getElem?_eq_getElem hIdxLt
        obtain ⟨exp', hExp', hActExp⟩ := hActualsExp idx p act hAtP hAtAct
        have hExpSame : exp' = expected := Except.ok.inj (hExp'.symm.trans hExp)
        subst exp'
        have hActK : act.leanCompatible k = true :=
          hPopCompat jc.decl.params.toList actuals fSets hLenActuals hFSets idx p act k hAtP hAtAct
            (by rw [hPFvar]; exact hKind)
        have hExpK : expected.leanCompatible k = true := hSymmTrans hActExp hActK
        exact (valueMatchesKind_of_leanCompatible_iff hExpK).mp hValExp
  have hOutImg' : LocalImage am { env := nextEnv, joins := jc.joins, result := sc.result }
      (fun _ => True) fn out := by
    rw [hEnvEq]
    exact {
      locals := hOutImg.locals
      shape := hOutImg.shape
      reads := hOutImg.reads
      physical := hOutImg.physical
    }
  refine ⟨out, hJInBranches, ⟨hOutImg'⟩, hOutVals, hNextKS, ?_⟩
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hAfterBr

/-! ## 7. Context- and label-generalized `.cases` and internal `.fap` helpers -/

/-- Every frame in a prefix is a `.label 0 [] _` frame (zero results, empty saved stack). -/
def AllEmptyLabels : List StructuredWasmFrame → Prop
  | [] => True
  | .label 0 [] _ :: rest => AllEmptyLabels rest
  | _ :: _ => False

/-- Execute ANY normalized multi-arm `.cases cs` (`scalarUInt8` or `objectTag`)
under arbitrary `ctx` (`joins`, `cachedDeclarations`, `closureCandidates?`) and
arbitrary `checkLabels`, preserving `curFlow.branches` inclusion! -/
theorem cases_step_exec_general
    {_mod : Spec.Module} {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {checkLabels : List Fir.Wasm.LabelTarget}
    {cs : LCNF.Cases .impure} {g : Spec.Check.Context}
    {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
    {am : AddrMap} {tables : ClosureTables}
    {discr : Spec.Value .bits32} {tag : Nat} {chosenAlt : LCNF.Alt .impure}
    {code : List Instruction} {program outer : Wasm.Program}
    {ls : Wasm.Locals} {store : Wasm.Store Host}
    {curLabels restWasm : List StructuredWasmFrame}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {initial : StructuredWasmState Host} {time : Nat} {flow : Flow}
    (hResolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hNorm : Spec.Check.normalized g cs.alts.toList = true)
    (hCompiled : compileCode ctx (.cases cs) = .ok code)
    (hEmitted : instructions art.symbolic fn labels code = .ok program)
    (hChecked : checkInstructions (fnCheckContextWithLabels art.symbolic fn checkLabels) (some []) code = .ok flow)
    (hImage : LocalImage am sc (fun _ => True) fn ls)
    (hEmpty : ls.values = [])
    (hKindSound : KindSound (fn.params.toList ++ fn.locals.toList) sc)
    (hHeap : MemRel reuse tables rt.heap store.host.runtime.heap am)
    (hReady : clearFailure store = store)
    (hGet : sc.get cs.discr = .ok discr)
    (hDiscr : Spec.discriminator rt.heap discr = .ok tag)
    (hFind : cs.alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some chosenAlt)
    (hAt : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), curLabels ++ restWasm⟩) :
    ∃ (branchCode : List Instruction) (branchProg : Wasm.Program)
      (branchLabels : LabelContext) (branchOuter : Wasm.Program)
      (extraLabels : List StructuredWasmFrame) (branchFlow : Flow) (steps : Nat),
      compileCode ctx chosenAlt.getCode = .ok branchCode ∧
      instructions art.symbolic fn branchLabels branchCode = .ok branchProg ∧
      checkInstructions (fnCheckContextWithLabels art.symbolic fn checkLabels) (some []) branchCode =
        .ok branchFlow ∧
      (∀ l ∈ branchFlow.branches, l ∈ flow.branches) ∧
      (∃ nNone, branchLabels = List.replicate nNone none ++ labels ∧
        extraLabels.length = nNone) ∧
      AllEmptyLabels extraLabels ∧
      (steps > 0 ∨ sizeOf chosenAlt.getCode < sizeOf (LCNF.Code.cases cs)) ∧
      atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + steps) =
        .inr ⟨store, .running ls (branchProg ++ branchOuter),
          (extraLabels ++ curLabels) ++ restWasm⟩ := by
  have hAdapted : CodeAdapted ctx art.symbolic fn labels (.cases cs) program :=
    ⟨code, hCompiled, hEmitted⟩
  obtain ⟨fallback, hFbComp, chainSym, hChainComp, hChainEmit⟩ :=
    FirTalos.Concrete.CodeAdapted.cases_eq hAdapted
  have hChainSymEq : chainSym = code := by
    have hCore := Fir.Wasm.finishCompileResult_eq_ok_iff.mp hCompiled
    rw [Fir.Wasm.compileCodeCore.eq_def] at hCore
    simp only at hCore
    cases hFbM : Fir.Wasm.compileCaseFallbackWithM (Fir.Wasm.compileCodeCore ctx) cs.alts.toList with
    | none => rw [hFbM] at hCore; cases hCore
    | some r =>
        cases r with
        | error _ => rw [hFbM] at hCore; cases hCore
        | ok fb' =>
            rw [hFbM] at hCore
            have hFb'Ok := FirTalos.Concrete.compileCaseFallback_eq_ok_of_core hFbM
            have hFbEq : fb' = fallback := Except.ok.inj (hFb'Ok.symm.trans hFbComp)
            subst fb'
            have hCh'Ok := FirTalos.Concrete.compileCaseChain_eq_ok_of_core hCore
            exact Except.ok.inj (hChainComp.symm.trans hCh'Ok)
  subst chainSym
  have hFindList : cs.alts.toList.find?
      (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some chosenAlt := by
    rw [Array.find?_toList]; exact hFind
  have walk : ∀ (alts : List (LCNF.Alt .impure))
      (nNone : Nat) (curSym : List Instruction) (curProg curOuter : Wasm.Program)
      (accLabels : List StructuredWasmFrame) (curTime : Nat) (curFlow : Flow),
      accLabels.length = nNone →
      Spec.Check.normalized g alts = true →
      Fir.Wasm.compileCaseFallback ctx alts = .ok fallback →
      Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode ctx)
        (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr alts fallback =
        .ok curSym →
      instructions art.symbolic fn (List.replicate nNone none ++ labels) curSym = .ok curProg →
      checkInstructions (fnCheckContextWithLabels art.symbolic fn checkLabels) (some []) curSym = .ok curFlow →
      alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some chosenAlt →
      AllEmptyLabels accLabels →
      atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial curTime =
        .inr ⟨store, .running ls (curProg ++ curOuter), (accLabels ++ curLabels) ++ restWasm⟩ →
      ∃ (branchCode : List Instruction) (branchProg : Wasm.Program)
        (nNoneOut : Nat) (branchOuter : Wasm.Program)
        (extraLabels : List StructuredWasmFrame) (branchFlow : Flow) (steps : Nat),
        compileCode ctx chosenAlt.getCode = .ok branchCode ∧
        instructions art.symbolic fn (List.replicate nNoneOut none ++ labels) branchCode = .ok branchProg ∧
        checkInstructions (fnCheckContextWithLabels art.symbolic fn checkLabels) (some []) branchCode =
          .ok branchFlow ∧
        (∀ l ∈ branchFlow.branches, l ∈ curFlow.branches) ∧
        extraLabels.length = nNoneOut ∧
        AllEmptyLabels extraLabels ∧
        (steps > 0 ∨ chosenAlt.getCode = match alts with | [.default b] => b | _ => chosenAlt.getCode) ∧
        atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (curTime + steps) =
          .inr ⟨store, .running ls (branchProg ++ branchOuter),
            (extraLabels ++ curLabels) ++ restWasm⟩ := by
    intro alts
    induction alts with
    | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hF; simp at hF
    | cons alt rest ih =>
        intro nNone curSym curProg curOuter accLabels curTime curFlow
          hAccLen hN hFb hCh hEm hChk hF hAll hCur
        cases alt with
        | alt _ _ _ h => nomatch h
        | default b =>
            have hRestNil : rest = [] := normalized_default_tail hN
            subst rest
            simp only [List.find?_cons_of_pos, Option.some.injEq] at hF
            subst chosenAlt
            have hFbB : compileCode ctx b = .ok fallback := by
              unfold Fir.Wasm.compileCaseFallback at hFb
              rw [Fir.Wasm.compileCaseFallbackWithM.eq_def] at hFb
              simpa [Fir.Wasm.isDefaultAlt] using hFb
            have hSymEq : curSym = fallback := by
              rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
              dsimp only at hCh
              rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
              exact (Except.ok.inj hCh).symm
            subst curSym
            exact ⟨fallback, curProg, nNone, curOuter, accLabels, curFlow, 0,
              by rw [Fir.LeanIR.CoreBodies.alt_getCode_default]; exact hFbB, hEm, hChk, fun _ h => h,
              hAccLen, hAll, .inr (Fir.LeanIR.CoreBodies.alt_getCode_default b), hCur⟩
        | ctorAlt info arm =>
            have hFbRest : Fir.Wasm.compileCaseFallback ctx rest = .ok fallback := by
              unfold Fir.Wasm.compileCaseFallback at hFb ⊢
              rw [Fir.Wasm.compileCaseFallbackWithM.eq_def] at hFb ⊢
              simpa [Fir.Wasm.isDefaultAlt] using hFb
            have hNRest : Spec.Check.normalized g rest = true := normalized_cons_ctor hN
            have hChainAdapted : CaseChainAdapted ctx art.symbolic fn
                (List.replicate nNone none ++ labels) cs.discr (.ctorAlt info arm :: rest) fallback curProg :=
              ⟨curSym, hCh, hEm⟩
            cases hMode : Fir.Wasm.caseDiscriminatorMode ctx cs.discr with
            | scalarUInt8 =>
                have hChUnf := hCh
                rw [Fir.Wasm.compileCaseChainWithM.eq_def, hMode] at hChUnf
                simp only [Fir.Wasm.caseConstructorTagFits] at hChUnf
                cases hFit : Fir.Wasm.constructorTagFitsUInt8 info with
                | false =>
                    simp [hFit, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
                      MonadExceptOf.throw, Bind.bind, Except.bind] at hChUnf
                | true =>
                    simp only [hFit, ↓reduceIte] at hChUnf
                    obtain ⟨thenSym, hThenComp, hChUnf⟩ := bind_success hChUnf
                    obtain ⟨elseSym, hElseComp, hSymEq⟩ := bind_success hChUnf
                    simp only [pure, Except.pure, Except.ok.injEq] at hSymEq
                    subst curSym
                    obtain ⟨hDisKind, ⟨ft, hThenChk, hSubThen⟩, ⟨fe, hElseChk, hSubElse⟩⟩ :=
                      checkInstructions_scalarUInt8_ifElse_labels hNodup hChk
                    obtain ⟨u, rfl⟩ := hKindSound hGet hDisKind
                    have hTagEq : tag = u.toNat := by
                      simpa [Spec.discriminator] using hDiscr.symm
                    subst tag
                    obtain ⟨thenProg, elseProg, discrIdx, hThenAd, hElseAd, hDiscrSlot, rfl⟩ :=
                      FirTalos.Concrete.CaseChainAdapted.scalarUInt8Constructor_eq hMode hFit hChainAdapted
                    obtain ⟨cVal, hLocC, hValRel⟩ := hImage.reads trivial hGet
                    cases hValRel with
                    | uint8 _ =>
                        obtain ⟨slot, hSlotEq, hPhys⟩ := hImage.physical hLocC
                        have hIdxSame : slot = discrIdx := Option.some.inj (hSlotEq.symm.trans hDiscrSlot)
                        subst slot
                        have hLsGet : ls.get discrIdx = some (.i32 (UInt32.ofNat u.toNat)) := by
                          simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt8_value] using hPhys
                        have hStep4 := scalarUInt8_test_exec hostedAtomic
                          (fun s => s.host.runtime.trace) (readReturn cache)
                          (classifyHeapTrap (viewEvents id) trap)
                          art.adapted.wasmModule hosts.env
                          (fun _ => rfl) (fun _ => rfl) rfl
                          (store := store)
                          (actual := UInt32.ofNat u.toNat) (tag := UInt32.ofNat info.cidx)
                          (thenBody := thenProg) (elseBody := elseProg) (rest := curOuter)
                          (frames := (accLabels ++ curLabels) ++ restWasm) hLsGet
                        have hAt4 := atTime_compose_returnMachine hCur hStep4
                        have hInfoLt : info.cidx < UInt32.size :=
                          Nat.lt_of_lt_of_le (of_decide_eq_true hFit) (by decide)
                        have hEqIff : UInt32.ofNat u.toNat = UInt32.ofNat info.cidx ↔ info.cidx = u.toNat := by
                          constructor
                          · intro h
                            have hN := congrArg UInt32.toNat h
                            simp [Nat.mod_eq_of_lt hInfoLt] at hN; exact hN.symm
                          · intro h; rw [h]
                        by_cases hHit : info.cidx = u.toNat
                        · have hHit32 : UInt32.ofNat u.toNat = UInt32.ofNat info.cidx := hEqIff.mpr hHit
                          simp only [hHit32, ↓reduceIte] at hAt4
                          simp only [List.find?_cons, hHit, beq_self_eq_true, Option.some.injEq] at hF
                          subst chosenAlt
                          obtain ⟨ts', hTs'C, hTs'E⟩ := hThenAd
                          have hTsSame : ts' = thenSym := Except.ok.inj (hTs'C.symm.trans hThenComp)
                          subst ts'
                          exact ⟨thenSym, thenProg, nNone + 1, [],
                            .label 0 [] curOuter :: accLabels, ft, 4,
                            by rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]; exact hThenComp,
                            by simpa [List.replicate_succ] using hTs'E, hThenChk,
                            hSubThen, by simp [hAccLen], hAll, .inl (by omega),
                            by simpa [List.cons_append, hEmpty] using hAt4⟩
                        · have hMiss32 : UInt32.ofNat u.toNat ≠ UInt32.ofNat info.cidx :=
                            fun h => hHit (hEqIff.mp h)
                          simp only [hMiss32, ↓reduceIte] at hAt4
                          have hBeqFalse : (info.cidx == u.toNat) = false := beq_eq_false_iff_ne.mpr hHit
                          simp only [List.find?_cons, hBeqFalse] at hF
                          obtain ⟨es', hEs'C, hEs'E⟩ := hElseAd
                          rw [← hMode] at hElseComp
                          have hEsSame : es' = elseSym := Except.ok.inj (hEs'C.symm.trans hElseComp)
                          subst es'
                          obtain ⟨bc, bp, nOut, bo, el, bf, st, h1, h2, h3, hSubB, hElLen, h4, _, h6⟩ :=
                            ih (nNone + 1) elseSym elseProg []
                              (.label 0 [] curOuter :: accLabels) (curTime + 4) fe
                              (by simp [hAccLen]) hNRest hFbRest hElseComp
                              (by simpa [List.replicate_succ] using hEs'E) hElseChk hF hAll
                              (by simpa [List.cons_append, hEmpty] using hAt4)
                          exact ⟨bc, bp, nOut, bo, el, bf, 4 + st, h1, h2, h3,
                            fun l hl => hSubElse l (hSubB l hl), hElLen, h4, .inl (by omega),
                            by rw [← Nat.add_assoc]; exact h6⟩
            | objectTag =>
                have hChUnf := hCh
                rw [Fir.Wasm.compileCaseChainWithM.eq_def, hMode] at hChUnf
                simp only [Fir.Wasm.caseConstructorTagFits] at hChUnf
                cases hFit : Fir.Wasm.constructorTagFitsUInt64 info with
                | false =>
                    simp [hFit, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
                      MonadExceptOf.throw, Bind.bind, Except.bind] at hChUnf
                | true =>
                    simp only [hFit, ↓reduceIte] at hChUnf
                    obtain ⟨thenSym, hThenComp, hChUnf⟩ := bind_success hChUnf
                    obtain ⟨elseSym, hElseComp, hSymEq⟩ := bind_success hChUnf
                    simp only [pure, Except.pure, Except.ok.injEq] at hSymEq
                    subst curSym
                    obtain ⟨⟨kDis, hDisKind, hDisObjLike⟩, ⟨ft, hThenChk, hSubThen⟩, ⟨fe, hElseChk, hSubElse⟩⟩ :=
                      checkInstructions_objectTag_ifElse_labels hNodup hChk
                    have hVM := hKindSound hGet hDisKind
                    have hDisNotScalar : ∀ sv, discr ≠ .scalar sv := by
                      intro sv hEq; subst discr
                      cases kDis <;>
                        simp [AbiKind.isObjectLike, ValueMatchesKind] at hDisObjLike hVM
                    obtain ⟨thenProg, elseProg, discrIdx, getTagIdx, hThenAd, hElseAd,
                      hDiscrSlot, hGetTagIdx, rfl⟩ :=
                      FirTalos.Concrete.CaseChainAdapted.objectConstructor_eq hMode hFit hChainAdapted
                    obtain ⟨cVal, hLocC, hValRel⟩ := hImage.reads trivial hGet
                    cases cVal with
                    | word64 _ => cases hValRel with | uint64 => exact False.elim (hDisNotScalar _ rfl)
                    | float32 _ => cases hValRel with | float32 => exact False.elim (hDisNotScalar _ rfl)
                    | float64 _ => cases hValRel with | float => exact False.elim (hDisNotScalar _ rfl)
                    | word32 w =>
                        have hObjRel := hValRel.toObjectRel hDisNotScalar
                        obtain ⟨hReadTag, hTag64ToNat⟩ :=
                          HeapRel.readTag_of_discriminator hHeap.heap hObjRel hDiscr
                        obtain ⟨slot, hSlotEq, hPhys⟩ := hImage.physical hLocC
                        have hIdxSame : slot = discrIdx := Option.some.inj (hSlotEq.symm.trans hDiscrSlot)
                        subst slot
                        have hLsGet : ls.get discrIdx = some (.i32 (UInt32.ofNat w.value)) := by
                          simpa [ConcreteValue.toLaneValue, physicalOfLane] using hPhys
                        have hStep5 := objectTag_test_exec (cache := cache) (trap := trap)
                          art.adaptedFromSource hResolved hGetTagIdx hLsGet hReadTag hReady hHeap hValRel hDisNotScalar hDiscr
                          (expectedTag := UInt64.ofNat info.cidx)
                          (thenBody := thenProg) (elseBody := elseProg) (rest := curOuter)
                          (frames := (accLabels ++ curLabels) ++ restWasm)
                        have hAt5 := atTime_compose_returnMachine hCur hStep5
                        have hInfoLt : info.cidx < UInt64.size := of_decide_eq_true hFit
                        have hEqIff : UInt64.ofNat tag = UInt64.ofNat info.cidx ↔ info.cidx = tag := by
                          constructor
                          · intro h
                            have hN := congrArg UInt64.toNat h
                            have hMod : (UInt64.ofNat info.cidx).toNat = info.cidx := by
                              simp [UInt64.toNat, UInt64.ofNat, Nat.mod_eq_of_lt hInfoLt]
                            rw [hTag64ToNat, hMod] at hN; exact hN.symm
                          · intro h; rw [h]
                        by_cases hHit : info.cidx = tag
                        · have hHit64 : UInt64.ofNat tag = UInt64.ofNat info.cidx := hEqIff.mpr hHit
                          simp only [hHit64, ↓reduceIte] at hAt5
                          simp only [List.find?_cons, hHit, beq_self_eq_true, Option.some.injEq] at hF
                          subst chosenAlt
                          obtain ⟨ts', hTs'C, hTs'E⟩ := hThenAd
                          have hTsSame : ts' = thenSym := Except.ok.inj (hTs'C.symm.trans hThenComp)
                          subst ts'
                          exact ⟨thenSym, thenProg, nNone + 1, [],
                            .label 0 [] curOuter :: accLabels, ft, 5,
                            by rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]; exact hThenComp,
                            by simpa [List.replicate_succ] using hTs'E, hThenChk,
                            hSubThen, by simp [hAccLen], hAll, .inl (by omega),
                            by simpa [List.cons_append, hEmpty] using hAt5⟩
                        · have hMiss64 : UInt64.ofNat tag ≠ UInt64.ofNat info.cidx :=
                            fun h => hHit (hEqIff.mp h)
                          simp only [hMiss64, ↓reduceIte] at hAt5
                          have hBeqFalse : (info.cidx == tag) = false := beq_eq_false_iff_ne.mpr hHit
                          simp only [List.find?_cons, hBeqFalse] at hF
                          obtain ⟨es', hEs'C, hEs'E⟩ := hElseAd
                          rw [← hMode] at hElseComp
                          have hEsSame : es' = elseSym := Except.ok.inj (hEs'C.symm.trans hElseComp)
                          subst es'
                          obtain ⟨bc, bp, nOut, bo, el, bf, st, h1, h2, h3, hSubB, hElLen, h4, _, h6⟩ :=
                            ih (nNone + 1) elseSym elseProg []
                              (.label 0 [] curOuter :: accLabels) (curTime + 5) fe
                              (by simp [hAccLen]) hNRest hFbRest hElseComp
                              (by simpa [List.replicate_succ] using hEs'E) hElseChk hF hAll
                              (by simpa [List.cons_append, hEmpty] using hAt5)
                          exact ⟨bc, bp, nOut, bo, el, bf, 5 + st, h1, h2, h3,
                            fun l hl => hSubElse l (hSubB l hl), hElLen, h4, .inl (by omega),
                            by rw [← Nat.add_assoc]; exact h6⟩
  obtain ⟨bc, bp, nOut, bo, el, bf, st, h1, h2, h3, hSub, hElLen, h4, hProg, h6⟩ :=
    walk cs.alts.toList 0 code program outer [] time flow rfl
      hNorm hFbComp hChainComp (by simpa using hChainEmit) hChecked hFindList trivial (by simpa using hAt)
  refine ⟨bc, bp, List.replicate nOut none ++ labels, bo, el, bf, st, h1, h2, h3, hSub,
    ⟨nOut, rfl, hElLen⟩, h4, ?_, h6⟩
  rcases hProg with hPos | _
  · exact .inl hPos
  · right
    have hMem : chosenAlt ∈ cs.alts.toList := List.mem_of_find?_eq_some hFindList
    have hSizeAlt : sizeOf chosenAlt.getCode < sizeOf chosenAlt := by
      exact Fir.LeanIR.CoreBodies.alt_getCode_size chosenAlt
    have hSizeList : sizeOf chosenAlt < sizeOf cs.alts.toList := List.sizeOf_lt_of_mem hMem
    have hSizeCs : sizeOf cs.alts.toList < sizeOf (LCNF.Code.cases cs) := by
      rcases cs with ⟨_, _, _, ⟨alts⟩⟩; simp [Fir.LeanIR.CoreBodies.cases_alts_mk]; omega
    omega

/-- Generalized resolved compilation record for any internal `.code` declaration
in an arbitrary compiled `HostedArtifact` (supporting arbitrary `caches` and
`closureCandidates?`). -/
structure GeneralInternalFuncEntry (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (d : Spec.Decl) (body : Spec.Code) where
  idx : Nat
  fnSym : Fir.Wasm.Function
  fWasm : Wasm.Function
  calleeProg : Wasm.Program
  nameEq : fnSym.name = d.name
  symAt : art.symbolic.functions[idx]? = some fnSym
  findIdx : art.symbolic.functions.findIdx? (·.name == d.name) = some idx
  noImport : findImportTarget? art.symbolic (.declaration d.name) = none
  callId : callIndex? art.symbolic (.declaration d.name) = some (art.symbolic.imports.size + idx)
  noWasmImport : art.adapted.wasmModule.imports[art.symbolic.imports.size + idx]? = none
  funcAt : art.adapted.wasmModule.funcs[idx]? = some fWasm
  lowered : lowerDeclWithClosureCandidates mod.program caches closureCands d = .ok (some fnSym)
  adaptedFn : FirTalos.function art.symbolic fnSym = .ok fWasm
  compiled : compileCode (entryContext mod fnSym caches closureCands) body = .ok fnSym.body
  emitted : instructions art.symbolic fnSym [] fnSym.body = .ok calleeProg
  bodyEq : fWasm.body = calleeProg ++ functionTerminal art.symbolic fnSym
  paramOrder : fnSym.params.toList.map Prod.fst = d.params.toList.map (·.fvarId)
  numParams : fWasm.numParams = d.params.size
  resultsLen : fWasm.results.length = 1
  validated : ∃ flow, checkInstructions (fnCheckContext art.symbolic fnSym) (some []) fnSym.body = .ok flow

def InternalFuncEntry.toGeneral {mod : Spec.Module} {art : HostedArtifact}
    {d : Spec.Decl} {body : Spec.Code}
    (e : InternalFuncEntry mod art d body) :
    GeneralInternalFuncEntry mod art #[] none d body where
  idx := e.idx
  fnSym := e.fnSym
  fWasm := e.fWasm
  calleeProg := e.calleeProg
  nameEq := e.nameEq
  symAt := e.symAt
  findIdx := e.findIdx
  noImport := e.noImport
  callId := e.callId
  noWasmImport := e.noWasmImport
  funcAt := e.funcAt
  lowered := e.lowered
  adaptedFn := e.adaptedFn
  compiled := e.compiled
  emitted := e.emitted
  bodyEq := e.bodyEq
  paramOrder := e.paramOrder
  numParams := e.numParams
  resultsLen := e.resultsLen
  validated := e.validated

theorem lowerDeclWithClosureCandidates_param_kindSound {mod : Spec.Module}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function}
    {vs : Array (Spec.Value .bits32)} {env : Spec.Env .bits32} {ty : ImpureType}
    (hUnique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (isCode : decl.value = .code body)
    (hLower : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fn))
    (plain : ∀ p ∈ decl.params, erasedOnlyParameter mod.program decl p = false)
    (hBind : Spec.bindParams [] decl.params vs = .ok env) :
    KindSound (fn.params.toList ++ fn.locals.toList) { env := env, result := some ty } := by
  -- Identical proof to `lowerDecl_param_kindSound`, independent of `caches` and `closureCands`!
  obtain ⟨paramLocals, _, bodyLocalsRef, _, _, hAddParams, _, _, _, _, _, hFnParams, _, hFnLocals, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode hLower
  have hSameAdd : addDeclarationParams mod.program decl [] = .ok paramLocals := hAddParams
  -- Reuse `lowerDecl_param_kindSound` via `lowerDecl_code_success_fields` directly:
  have hSizeEq : decl.params.size = vs.size := (Spec.RC.bindParams_typed hBind).1
  rw [Fir.LeanIR.Spec.RC.bind_eq [] hSizeEq] at hBind
  -- Wait: `addDeclarationParams_checkedRows` is private in HostedBackend! Open it or prove directly!
  -- Actually let's check: we can just use `lowerDecl` when `caches = #[]` and `closureCands = none`,
  -- OR prove it directly in 40 lines using `checkedParamRows`! Let's check if `addDeclarationParams_checkedRows`
  -- is already openable via `open private`!
  -- Let's check with `lowerDecl_code_success_fields` + direct foldlM induction on `decl.params`!
  have hFoldParam : ∀ (ps : List Spec.Param) (vsL : List (Spec.Value .bits32))
      (accLoc : LocalKinds) (outLoc : LocalKinds) (accEnv outEnv : Spec.Env .bits32),
      (ps.map fun p => p.fvarId.name).Nodup →
      ps.length = vsL.length →
      (∀ q ∈ ps, erasedOnlyParameter mod.program decl q = false) →
      ps.foldlM (fun locals param => do
        let kind ← checkedDeclarationParamKind mod.program decl param
        return insertLocal locals param.fvarId kind) accLoc = .ok outLoc →
      Fir.LeanIR.Spec.RC.bindList accEnv ps vsL = .ok outEnv →
      (∀ x v k, (x, v) ∈ accEnv → findLocalKind? accLoc x = some k → ValueMatchesKind k v) →
      (∀ x v, (x, v) ∈ accEnv → x.name ∉ ps.map (·.fvarId.name)) →
      ∀ x v k, (x, v) ∈ outEnv → findLocalKind? outLoc x = some k → ValueMatchesKind k v := by
    intro ps
    induction ps with
    | nil =>
        intro vsL accLoc outLoc accEnv outEnv _ hLen _ hFold hB hAcc _ x v k hMem hKind
        cases vsL with
        | cons _ _ => simp at hLen
        | nil =>
            simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hFold; subst outLoc
            simp only [Fir.LeanIR.Spec.RC.bindList, Except.ok.injEq] at hB; subst outEnv
            exact hAcc x v k hMem hKind
    | cons p ps' ih =>
        intro vsL accLoc outLoc accEnv outEnv hNd hLen hPlain hFold hB hAcc hDisj x v k hMem hKind
        have hNdC := List.nodup_cons.mp hNd
        cases vsL with
        | nil => simp at hLen
        | cons a as' =>
            rw [List.foldlM_cons] at hFold
            obtain ⟨midLoc, hMidLoc, hFoldRest⟩ := bind_success hFold
            obtain ⟨kP, hKP, hMidEq⟩ := bind_success hMidLoc
            simp only [pure, Except.pure, Except.ok.injEq] at hMidEq; subst midLoc
            simp only [Fir.LeanIR.Spec.RC.bindList] at hB
            obtain ⟨tP, hTP, hB⟩ := bind_success hB
            obtain ⟨vP, hVP, hBRest⟩ := bind_success hB
            have hTyP : ImpureType.ofExpr? p.type = some tP := by
              unfold Spec.need at hTP; split at hTP <;> cases hTP; assumption
            have hValKP : ValueMatchesKind kP vP := by
              unfold checkedDeclarationParamKind checkedAbiKind? at hKP
              rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? p.type tP hTyP] at hKP
              cases hAbi : Fir.Wasm.impureTypeToAbiKind? tP with
              | none =>
                  simp only [hAbi, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at hKP
                  subst kP
                  have hVoid : tP = .void := by
                    cases tP with
                    | void => rfl
                    | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi
                    | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi
                  subst tP
                  unfold Spec.checkedValue at hVP
                  have hVCond : (ImpureType.void == .erased || ImpureType.void == .void) = true := rfl
                  rw [hVCond] at hVP; simp only [↓reduceIte] at hVP
                  obtain ⟨_, _, hVP⟩ := bind_success hVP; cases hVP; rfl
              | some kT =>
                  simp only [hAbi, pure, Except.pure, Bind.bind, Except.bind] at hKP
                  have hValKT : ValueMatchesKind kT vP := by
                    unfold Spec.checkedValue at hVP
                    split at hVP
                    · rename_i hCond
                      obtain ⟨_, _, hVP⟩ := bind_success hVP; cases hVP
                      cases tP with
                      | erased => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi; subst kT; rfl
                      | void => simp [Fir.Wasm.impureTypeToAbiKind?] at hAbi
                      | scalar s => cases s <;> cases hCond
                      | _ => cases hCond
                    · obtain ⟨_, hEns, hVP⟩ := bind_success hVP; cases hVP
                      have hMatch : a.matchesType tP = true := by
                        unfold Spec.ensure at hEns; split at hEns <;> simp_all
                      exact valueMatchesKind_of_matchesType hAbi hMatch
                  by_cases hEr : erasedOnlyParameter mod.program decl p = true
                  · simp [hPlain p List.mem_cons_self] at hEr
                  · simp only [hEr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hKP; subst kP
                    exact hValKT
            apply ih as' (insertLocal accLoc p.fvarId kP) outLoc ((p.fvarId, vP) :: accEnv) outEnv
              hNdC.2 (by simpa using hLen) (fun q hq => hPlain q (List.mem_cons_of_mem _ hq)) hFoldRest hBRest _ _ x v k hMem hKind
            · intro x' v' k' hM' hK'
              rcases List.mem_cons.mp hM' with hHead | hOld
              · cases hHead
                rw [findLocalKind?_insertLocal, ite_eq_left rfl] at hK'
                cases hK'; exact hValKP
              · have hNe : p.fvarId.name ≠ x'.name := fun hEq =>
                  hDisj x' v' hOld (by simp [hEq])
                rw [findLocalKind?_insertLocal, ite_eq_right hNe] at hK'
                exact hAcc x' v' k' hOld hK'
            · intro x' v' hM'
              rcases List.mem_cons.mp hM' with hHead | hOld
              · cases hHead; exact hNdC.1
              · intro hIn; exact hDisj x' v' hOld (List.mem_cons_of_mem _ hIn)
  have hAddList : decl.params.toList.foldlM (fun locals param => do
      let kind ← checkedDeclarationParamKind mod.program decl param
      return insertLocal locals param.fvarId kind) [] = .ok paramLocals := by
    simpa [addDeclarationParams, Array.foldlM_toList] using hSameAdd
  have hRevLookup : ∀ (xs : LocalKinds) (x : FVarId),
      (xs.map fun r => r.fst.name).Nodup →
      findLocalKind? xs.reverse x = findLocalKind? xs x := by
    intro xs x hNd
    induction xs with
    | nil => rfl
    | cons r rs ih =>
        have hNdC := List.nodup_cons.mp hNd
        simp only [List.reverse_cons]
        have hAppend : ∀ (a b : LocalKinds),
            findLocalKind? (a ++ b) x = (findLocalKind? a x).or (findLocalKind? b x) := by
          intro a; induction a with
          | nil => intro _; simp [findLocalKind?]
          | cons u us ihA =>
              intro b; simp only [List.cons_append, findLocalKind?]
              by_cases hEq : u.1.name = x.name
              · simp [hEq]
              · simp [beq_eq_false_iff_ne.mpr hEq, ihA b]
        rw [hAppend, ih hNdC.2]
        by_cases hEq : r.1.name = x.name
        · have hNotIn : findLocalKind? rs x = none := by
            have go : ∀ (zs : LocalKinds), x.name ∉ zs.map (·.fst.name) → findLocalKind? zs x = none := by
              intro zs; induction zs with
              | nil => intro _; rfl
              | cons z zs' ihZ =>
                  intro hNot; simp only [List.map_cons, List.mem_cons, not_or] at hNot
                  simp [findLocalKind?, beq_eq_false_iff_ne.mpr (Ne.symm hNot.1), ihZ hNot.2]
            exact go rs (hEq ▸ hNdC.1)
          simp [findLocalKind?, hEq, hNotIn]
        · simp only [findLocalKind?, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
          cases findLocalKind? rs x <;> rfl
  have hParamNd : (paramLocals.map fun r => r.fst.name).Nodup := by
    have go : ∀ (ps : List Spec.Param) (ac oc : LocalKinds),
        (ac.map fun r => r.fst.name).Nodup →
        ps.foldlM (fun locals param => do
          let kind ← checkedDeclarationParamKind mod.program decl param
          return insertLocal locals param.fvarId kind) ac = .ok oc →
        (oc.map fun r => r.fst.name).Nodup := by
      intro ps; induction ps with
      | nil => intro ac oc hN h; simp [pure, Except.pure] at h; subst oc; exact hN
      | cons p ps' ih =>
          intro ac oc hN h; rw [List.foldlM_cons] at h
          obtain ⟨m, hm, hr⟩ := bind_success h
          obtain ⟨k, _, hm⟩ := bind_success hm
          simp only [pure, Except.pure, Except.ok.injEq] at hm; subst m
          exact ih _ _ (insertLocal_names_nodup ac p.fvarId k hN) hr
    exact go decl.params.toList [] paramLocals (by simp) hAddList
  have hInParams : ∀ x v, (x, v) ∈ env → ∃ k, findLocalKind? paramLocals x = some k := by
    intro x v hMem
    have hXIn : x.name ∈ decl.params.toList.map (·.fvarId.name) := by
      have go : ∀ (ps : List Spec.Param) (vsL : List (Spec.Value .bits32)) (ac oe : Spec.Env .bits32),
          ps.length = vsL.length → Fir.LeanIR.Spec.RC.bindList ac ps vsL = .ok oe →
          ∀ y w, (y, w) ∈ oe → (y, w) ∈ ac ∨ y.name ∈ ps.map (·.fvarId.name) := by
        intro ps; induction ps with
        | nil =>
            intro vsL ac oe hL hB y w hM
            cases vsL with
            | cons _ _ => simp at hL
            | nil => simp [Fir.LeanIR.Spec.RC.bindList] at hB; subst oe; exact .inl hM
        | cons p ps' ih =>
            intro vsL ac oe hL hB y w hM
            cases vsL with
            | nil => simp at hL
            | cons a as' =>
                simp only [Fir.LeanIR.Spec.RC.bindList] at hB
                obtain ⟨_, _, hB⟩ := bind_success hB
                obtain ⟨vP, _, hB⟩ := bind_success hB
                rcases ih as' ((p.fvarId, vP) :: ac) oe (by simpa using hL) hB y w hM with hA | hP
                · rcases List.mem_cons.mp hA with hH | hO
                  · cases hH; exact .inr (by simp)
                  · exact .inl hO
                · exact .inr (List.mem_cons_of_mem _ hP)
      rcases go decl.params.toList vs.toList [] env (by simpa using hSizeEq) hBind x v hMem with hE | hP
      · cases hE
      · exact hP
    have goFind : ∀ (ps : List Spec.Param) (ac oc : LocalKinds),
        ps.foldlM (fun locals param => do
          let kind ← checkedDeclarationParamKind mod.program decl param
          return insertLocal locals param.fvarId kind) ac = .ok oc →
        (x.name ∈ ps.map (·.fvarId.name) ∨ (findLocalKind? ac x).isSome) →
        (findLocalKind? oc x).isSome := by
      intro ps; induction ps with
      | nil =>
          intro ac oc h hOr; simp [pure, Except.pure] at h; subst oc
          rcases hOr with hN | hS
          · cases hN
          · exact hS
      | cons p ps' ih =>
          intro ac oc h hOr; rw [List.foldlM_cons] at h
          obtain ⟨m, hm, hr⟩ := bind_success h
          obtain ⟨k, _, hm⟩ := bind_success hm
          simp only [pure, Except.pure, Except.ok.injEq] at hm; subst m
          apply ih _ _ hr
          rcases hOr with hIn | hS
          · rcases List.mem_cons.mp hIn with hEq | hT
            · right; rw [findLocalKind?_insertLocal, ite_eq_left hEq.symm]; rfl
            · left; exact hT
          · right
            by_cases hEq : p.fvarId.name = x.name
            · rw [findLocalKind?_insertLocal, ite_eq_left hEq]; rfl
            · rw [findLocalKind?_insertLocal, ite_eq_right hEq]; exact hS
    have hIsSome := goFind decl.params.toList [] paramLocals hAddList (.inl hXIn)
    cases hF : findLocalKind? paramLocals x with
    | none => simp [hF] at hIsSome
    | some k => exact ⟨k, rfl⟩
  intro x v k hGet hKind
  have hLook := Spec.need_ok hGet
  have hMem : (x, v) ∈ env := by
    obtain ⟨l, r, hEq, _⟩ := List.lookup_eq_some_iff.mp hLook
    change env = l ++ (x, v) :: r at hEq; rw [hEq]; simp
  obtain ⟨k0, hK0⟩ := hInParams x v hMem
  have hApp : ∀ (a b : LocalKinds), findLocalKind? (a ++ b) x = (findLocalKind? a x).or (findLocalKind? b x) := by
    intro a; induction a with
    | nil => intro _; simp [findLocalKind?]
    | cons u us ihA =>
        intro b; simp only [List.cons_append, findLocalKind?]
        by_cases hEq : u.1.name = x.name
        · simp [hEq]
        · simp [beq_eq_false_iff_ne.mpr hEq, ihA b]
  rw [hFnParams, hFnLocals] at hKind
  have hKind' : findLocalKind? (paramLocals.reverse ++ bodyLocalsRef.reverse) x = some k := by
    simpa using hKind
  rw [hApp, hRevLookup paramLocals x hParamNd, hK0] at hKind'
  cases hKind'
  exact hFoldParam decl.params.toList vs.toList [] paramLocals [] env hUnique
    (by simpa using hSizeEq) (fun q mem => plain q (Array.mem_toList_iff.mp mem))
    hAddList hBind (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
    x v k hMem hK0

theorem lowerDeclWithClosureCandidates_resultKind_sound {program : ImpureProgram}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function} {ty : ImpureType}
    (isCode : decl.value = .code body)
    (hTy : ImpureType.ofExpr? decl.type = some ty)
    (hKept : ty ≠ .erased ∧ ty ≠ .void)
    (hLower : lowerDeclWithClosureCandidates program caches closureCands decl = .ok (some fn)) :
    ∃ kRet, fn.results = #[kRet] ∧
      ∀ ky v, kRet.leanCompatible ky = true → v.matchesType ty = true → ValueMatchesKind ky v := by
  obtain ⟨_, _, _, _, results, _, _, _, _, hRes, _, _, hFnRes, _, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode hLower
  have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type ty hTy
  have hSome : ∃ kDecl, Fir.Wasm.impureTypeToAbiKind? ty = some kDecl := by
    cases ty with
    | void => exact False.elim (hKept.2 rfl)
    | erased => exact False.elim (hKept.1 rfl)
    | scalar s => cases s <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  obtain ⟨kDecl, hKDecl⟩ := hSome
  have hResCompat : ∃ kRet, results = #[kRet] ∧ kRet.leanCompatible kDecl = true := by
    cases hEff : Fir.Wasm.effectiveDeclarationResultKind? decl with
    | none =>
        rw [hEff] at hRes
        have hRK : Fir.Wasm.resultKinds decl.type = .ok #[kDecl] := by
          simp [Fir.Wasm.resultKinds, hAbi, hKDecl, Bind.bind, Except.bind, pure, Except.pure]
        rw [hRK] at hRes; cases hRes
        exact ⟨kDecl, rfl, by cases kDecl <;> rfl⟩
    | some kEff =>
        rw [hEff] at hRes; simp only at hRes
        refine ⟨kEff, hRes, ?_⟩
        unfold Fir.Wasm.effectiveDeclarationResultKind? at hEff
        rw [hAbi, hKDecl] at hEff
        simp only [Bind.bind, Option.bind] at hEff
        by_cases hTo : (kDecl != .tobject) = true
        · simp only [hTo, ↓reduceIte, pure, Option.some.injEq] at hEff
          subst kEff; cases kDecl <;> rfl
        · have hIsTo : kDecl = .tobject := by cases kDecl <;> simp_all
          subst kDecl
          simp only [hTo, Bool.false_eq_true, ↓reduceIte, isCode] at hEff
          split at hEff
          · split at hEff
            · rename_i act _
              by_cases hRef : act.refines .tobject = true
              · simp only [hRef, ↓reduceIte, Option.some.injEq] at hEff; subst kEff
                cases act <;> simp [AbiKind.refines, AbiKind.leanCompatible, AbiKind.isObjectLike] at hRef ⊢
              · simp only [hRef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEff
                subst kEff; rfl
            · simp only [pure, Option.some.injEq] at hEff; subst kEff; rfl
          · simp only [pure, Option.some.injEq] at hEff; subst kEff; rfl
  obtain ⟨kRet, rfl, hRetCompat⟩ := hResCompat
  refine ⟨kRet, hFnRes, ?_⟩
  intro ky v hCompat hMatch
  have hVMDecl := valueMatchesKind_of_matchesType hKDecl hMatch
  have hVMRet := (valueMatchesKind_of_leanCompatible_iff hRetCompat).mpr hVMDecl
  exact (valueMatchesKind_of_leanCompatible_iff hCompat).mp hVMRet

/-- Generalizes `lowerDeclWithClosureCandidates_resultKind_sound` to every non-`.void`
return type `ty` (including `ty = .erased`, which lowers to `fn.results = #[.erased]`). -/
theorem lowerDeclWithClosureCandidates_resultKind_sound_not_void
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function} {ty : ImpureType}
    (isCode : decl.value = .code body)
    (hTy : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hLower : lowerDeclWithClosureCandidates program caches closureCands decl = .ok (some fn)) :
    ∃ kRet, fn.results = #[kRet] ∧
      ∀ ky v, kRet.leanCompatible ky = true → v.matchesType ty = true → ValueMatchesKind ky v := by
  by_cases hErased : ty = .erased
  · subst ty
    obtain ⟨_, _, _, _, results, _, _, _, _, hRes, _, _, hFnRes, _, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode hLower
    have hAbi : Fir.Wasm.abiKind? decl.type = .ok (some .erased) := by
      simpa [Fir.Wasm.impureTypeToAbiKind?] using
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type .erased hTy
    have hEff : Fir.Wasm.effectiveDeclarationResultKind? decl = some .erased := by
      simp [Fir.Wasm.effectiveDeclarationResultKind?, hAbi]
    rw [hEff] at hRes
    have hFnResEq : fn.results = #[.erased] := hFnRes.trans hRes
    refine ⟨.erased, hFnResEq, ?_⟩
    intro ky v hCompat hMatch
    have hVMEr : ValueMatchesKind .erased v :=
      valueMatchesKind_of_matchesType (ty := .erased) (k := .erased) rfl hMatch
    exact (valueMatchesKind_of_leanCompatible_iff hCompat).mp hVMEr
  · exact lowerDeclWithClosureCandidates_resultKind_sound isCode hTy ⟨hErased, hNotVoid⟩ hLower

/-- Generalized `directCall_eval_args` working for ANY `ctx` (arbitrary `joins`,
`cachedDeclarations`, `closureCandidates?`) and allowing erased-valued local
variables as well as literal `.erased` arguments (`sc.arg a = .ok .erased`). -/
theorem directCall_eval_args_general
    {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {calleeDecl : Spec.Decl} {args : Array Spec.Arg}
    {argCode : List Instruction} {argKinds : Array AbiKind} {argProg rest : Wasm.Program}
    {sc : Spec.Scope .bits32} {am : AddrMap} {ls : Wasm.Locals}
    {rawVals : Array (Spec.Value .bits32)} {calleeEnv : Spec.Env .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {frames : List StructuredWasmFrame} {time : Nat}
    (hArgsComp : compileDeclarationArguments ctx calleeDecl args = .ok (argCode, argKinds))
    (hArgsEmit : instructions source fn labels argCode = .ok argProg)
    (hImage : LocalImage am sc (fun _ => True) fn ls)
    (hEmpty : ls.values = [])
    (hRaw : args.mapM sc.arg = .ok rawVals)
    (hBind : Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv)
    (hErased : ∀ (i : Nat) p a,
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → sc.arg a = .ok .erased)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (argProg ++ rest), frames⟩) :
    ∃ (cs : List ConcreteValue) (boundVals : List (Spec.Value .bits32)),
      cs.length = calleeDecl.params.size ∧
      boundVals.length = calleeDecl.params.size ∧
      calleeEnv = (Spec.RC.pairs calleeDecl.params.toList boundVals).reverse ∧
      TraceRel (SpecValueRel am) cs.toArray boundVals.toArray ∧
      atTime (returnMachine cache trap wm env) initial (time + calleeDecl.params.size) =
        .inr ⟨store, .running
          { ls with values := (cs.map fun c => physicalOfLane c.toLaneValue).reverse }
          rest, frames⟩ := by
  have hMapList : args.toList.mapM sc.arg = .ok rawVals.toList := by
    rw [Array.mapM_eq_mapM_toList] at hRaw
    cases hL : args.toList.mapM sc.arg with
    | error _ => simp [hL] at hRaw
    | ok zs => simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hRaw; subst rawVals; simp
  have hSizeRaw : args.size = rawVals.size := by
    have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
        xs.mapM sc.arg = .ok ys → xs.length = ys.length := by
      intro xs; induction xs with
      | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
      | cons _ _ ih =>
          intro ys h; rw [List.mapM_cons] at h
          obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨vs, hVs, hEq⟩ := bind_success h
          simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst ys; simp [ih vs hVs]
    simpa using go args.toList rawVals.toList hMapList
  have hSizeParam : calleeDecl.params.size = rawVals.size := (Spec.RC.bindParams_typed hBind).1
  have hSizeArgs : args.size = calleeDecl.params.size := hSizeRaw.trans hSizeParam.symm
  rw [Fir.LeanIR.Spec.RC.bind_eq [] hSizeParam] at hBind
  unfold compileDeclarationArguments at hArgsComp
  simp only [bne_iff_ne, ne_eq, hSizeArgs, not_true_eq_false, ↓reduceIte] at hArgsComp
  rw [← Array.foldlM_toList] at hArgsComp
  have evalOne : ∀ (p : Spec.Param) (a : Spec.Arg) (rawV boundV : Spec.Value .bits32)
      (t : ImpureType) (c1 : List Instruction) (k1 : AbiKind) (p1 tailP : Wasm.Program)
      (curVals : List Wasm.Value) (curTime : Nat),
      compileDeclarationArgument ctx p a = .ok (c1, k1) →
      instructions source fn labels c1 = .ok p1 →
      sc.arg a = .ok rawV →
      ImpureType.ofExpr? p.type = some t →
      Spec.checkedValue rawV t = .ok boundV →
      (t = .erased → sc.arg a = .ok .erased) →
      atTime (returnMachine cache trap wm env) initial curTime =
        .inr ⟨store, .running { ls with values := curVals } (p1 ++ tailP), frames⟩ →
      ∃ c : ConcreteValue, SpecValueRel am c boundV ∧
        atTime (returnMachine cache trap wm env) initial (curTime + 1) =
          .inr ⟨store, .running { ls with values := physicalOfLane c.toLaneValue :: curVals }
            tailP, frames⟩ := by
    intro p a rawV boundV t c1 k1 p1 tailP curVals curTime hComp hEmit hArg hTy hChk hEr hCur
    unfold compileDeclarationArgument at hComp
    obtain ⟨⟨argC, argK⟩, hCompileA, hComp⟩ := bind_success hComp
    obtain ⟨abi?, hAbiChk, hComp⟩ := bind_success hComp
    have hAbiEq : checkedAbiKind? p.type = .ok (Fir.Wasm.impureTypeToAbiKind? t) := by
      unfold checkedAbiKind?; rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? p.type t hTy]; rfl
    rw [hAbiEq] at hAbiChk; cases hAbiChk
    cases hImpAbi : Fir.Wasm.impureTypeToAbiKind? t with
    | none =>
        have hTVoid : t = .void := by
          cases t with
          | void => rfl
          | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hImpAbi
          | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hImpAbi
        subst hTVoid
        simp only [hImpAbi, pure, Except.pure, Except.ok.injEq] at hComp
        obtain ⟨rfl, rfl⟩ := hComp
        simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at hEmit; subst p1
        have hBoundEr : boundV = .erased := by
          unfold Spec.checkedValue at hChk
          have hFlag : (ImpureType.void == .erased || ImpureType.void == .void) = true := rfl
          simp only [hFlag, ↓reduceIte] at hChk
          obtain ⟨_, _, hChk⟩ := bind_success hChk
          simp only [pure, Except.pure, Except.ok.injEq] at hChk; exact hChk.symm
        subst boundV
        refine ⟨.word32 Word32.zero, .erased, ?_⟩
        rw [atTime_succ, hCur]
        simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def,
          ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
    | some kParam =>
        simp only [hImpAbi, pure, Except.pure, Except.ok.injEq] at hComp
        obtain ⟨rfl, rfl⟩ := hComp
        have hNotVoid : t ≠ .void := by intro h; subst h; simp [Fir.Wasm.impureTypeToAbiKind?] at hImpAbi
        have hBoundEq : boundV = rawV := by
          by_cases hIsEr : t = .erased
          · subst hIsEr
            have hRawEr : rawV = .erased := Except.ok.inj (hArg.symm.trans (hEr rfl))
            subst rawV
            unfold Spec.checkedValue at hChk
            have hFlag : (ImpureType.erased == .erased || ImpureType.erased == .void) = true := rfl
            simp only [hFlag, ↓reduceIte] at hChk
            obtain ⟨_, _, hChk⟩ := bind_success hChk
            simp only [pure, Except.pure, Except.ok.injEq] at hChk; exact hChk.symm
          · have hUnmasked : (t == .erased || t == .void) = false := by
              cases t with
              | erased => exact False.elim (hIsEr rfl)
              | void => exact False.elim (hNotVoid rfl)
              | scalar s => cases s <;> rfl
              | _ => rfl
            unfold Spec.checkedValue at hChk
            simp only [hUnmasked, Bool.false_eq_true, ↓reduceIte] at hChk
            obtain ⟨_, _, hChk⟩ := bind_success hChk
            simp only [pure, Except.pure, Except.ok.injEq] at hChk; exact hChk.symm
        subst boundV
        rcases compileArg_shape hCompileA with ⟨rfl, rfl, _⟩ | ⟨y, rfl, rfl, _⟩
        · simp only [Spec.Scope.arg, Except.ok.injEq] at hArg; subst rawV
          simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at hEmit; subst p1
          refine ⟨.word32 Word32.zero, .erased, ?_⟩
          rw [atTime_succ, hCur]
          simp [returnMachine, targetStepWithTerminal, hostedAtomic, Wasm.execOne.eq_def,
            ConcreteValue.toLaneValue, physicalOfLane, Word32.zero]
        · obtain ⟨c, hLoc, hRel⟩ := hImage.reads trivial hArg
          obtain ⟨idx, hSlot, hPhys⟩ := hImage.physical hLoc
          simp only [instructions, instruction_localGet hSlot, Bind.bind, Except.bind,
            pure, Except.pure, Except.ok.injEq] at hEmit; subst p1
          have hExec : Wasm.execOne 1 wm store { ls with values := curVals } (.localGet idx) env =
              .Fallthrough store { ls with values := physicalOfLane c.toLaneValue :: curVals } := by
            simp only [Wasm.execOne.eq_def, show ({ ls with values := curVals } : Wasm.Locals).get idx =
              some (physicalOfLane c.toLaneValue) from hPhys]
          refine ⟨c, hRel, ?_⟩
          rw [atTime_succ, hCur]
          simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal,
            hostedAtomic, ↓reduceIte, hExec]
  have hStepList : ∀ (ps : List Spec.Param) (as : List Spec.Arg) (rvs : List (Spec.Value .bits32))
      (accCode outCode : List Instruction) (accKinds outKinds : Array AbiKind)
      (accEnv : Spec.Env .bits32) (accCs : List ConcreteValue)
      (remProg : Wasm.Program) (curTime : Nat),
      ps.length = as.length → as.length = rvs.length →
      as.mapM sc.arg = .ok rvs →
      (ps.zip as).foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
        let expected ← checkedDeclarationParamKind ctx.program calleeDecl pair.fst
        let (argument, actual) ← compileDeclarationArgument ctx pair.fst pair.snd
        unless actual.leanCompatible expected do
          throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
        return (acc.1 ++ argument, acc.2.push actual)) (accCode, accKinds) = .ok (outCode, outKinds) →
      (∃ remCode, outCode = accCode ++ remCode ∧ instructions source fn labels remCode = .ok remProg) →
      Fir.LeanIR.Spec.RC.bindList accEnv ps rvs = .ok calleeEnv →
      (∀ (j : Nat) p a, ps[j]? = some p → as[j]? = some a →
        ImpureType.ofExpr? p.type = some .erased → sc.arg a = .ok .erased) →
      atTime (returnMachine cache trap wm env) initial curTime =
        .inr ⟨store, .running { ls with values := (accCs.map fun c => physicalOfLane c.toLaneValue).reverse }
          (remProg ++ rest), frames⟩ →
      ∃ (cs : List ConcreteValue) (bs : List (Spec.Value .bits32)),
        cs.length = ps.length ∧ bs.length = ps.length ∧
        calleeEnv = (Spec.RC.pairs ps bs).reverse ++ accEnv ∧
        List.Forall₂ (SpecValueRel am) cs bs ∧
        atTime (returnMachine cache trap wm env) initial (curTime + ps.length) =
          .inr ⟨store, .running
            { ls with values := ((accCs ++ cs).map fun c => physicalOfLane c.toLaneValue).reverse }
            rest, frames⟩ := by
    intro ps; induction ps with
    | nil =>
        intro as rvs accCode outCode accKinds outKinds accEnv accCs remProg curTime hL1 hL2 _ hFold hEmit hB _ hCur
        cases as with
        | cons _ _ => simp at hL1
        | nil =>
            cases rvs with
            | cons _ _ => simp at hL2
            | nil =>
                simp only [List.zip_nil_left, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hFold
                obtain ⟨rfl, rfl⟩ := hFold
                obtain ⟨remCode, hRemEq, hRemEmit⟩ := hEmit
                have hRemNil : remCode = [] := by
                  have := congrArg List.length hRemEq; simp at this; exact this
                subst remCode
                simp only [instructions, pure, Except.pure, Except.ok.injEq] at hRemEmit; subst remProg
                simp only [Fir.LeanIR.Spec.RC.bindList, Except.ok.injEq] at hB; subst calleeEnv
                exact ⟨[], [], rfl, rfl, by simp [Spec.RC.pairs], .nil, by simpa using hCur⟩
    | cons p ps ih =>
        intro as rvs accCode outCode accKinds outKinds accEnv accCs remProg curTime hL1 hL2 hMap hFold hEmit hB hEr hCur
        cases as with
        | nil => simp at hL1
        | cons a as' =>
            cases rvs with
            | nil => simp at hL2
            | cons rv rvs' =>
                rw [List.mapM_cons] at hMap
                obtain ⟨rv', hArgA, hMap⟩ := bind_success hMap
                obtain ⟨rvs'', hMapRest, hMapEq⟩ := bind_success hMap
                simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq] at hMapEq
                obtain ⟨rfl, rfl⟩ := hMapEq
                rw [List.zip_cons_cons, List.foldlM_cons] at hFold
                obtain ⟨mid, hMid, hFoldRest⟩ := bind_success hFold
                obtain ⟨expected, _, hMid⟩ := bind_success hMid
                obtain ⟨⟨c1, k1⟩, hComp1, hMid⟩ := bind_success hMid
                by_cases hCompat : k1.leanCompatible expected = true
                · simp only [hCompat, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hMid
                  subst mid
                  simp only [Fir.LeanIR.Spec.RC.bindList] at hB
                  obtain ⟨t, hNeedT, hB⟩ := bind_success hB
                  obtain ⟨bv, hChkV, hBRest⟩ := bind_success hB
                  have hTyP : ImpureType.ofExpr? p.type = some t := by
                    unfold Spec.need at hNeedT; split at hNeedT <;> cases hNeedT; assumption
                  have hPrefix : ∃ tailCode, outCode = (accCode ++ c1) ++ tailCode := by
                    have goP : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction)
                        (ak ok : Array AbiKind),
                        prs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
                          let expected ← checkedDeclarationParamKind ctx.program calleeDecl pair.fst
                          let (argument, actual) ← compileDeclarationArgument ctx pair.fst pair.snd
                          unless actual.leanCompatible expected do
                            throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
                          return (acc.1 ++ argument, acc.2.push actual)) (ac, ak) = .ok (oc, ok) →
                        ∃ suf, oc = ac ++ suf := by
                      intro prs; induction prs with
                      | nil => intro ac oc ak ok h; simp [pure, Except.pure] at h; obtain ⟨rfl, _⟩ := h; exact ⟨[], by simp⟩
                      | cons pr prs' ihP =>
                          intro ac oc ak ok h; rw [List.foldlM_cons] at h
                          obtain ⟨m, hm, hr⟩ := bind_success h
                          obtain ⟨exp', _, hm⟩ := bind_success hm
                          obtain ⟨⟨c', k'⟩, _, hm⟩ := bind_success hm
                          by_cases hC' : k'.leanCompatible exp' = true
                          · simp only [hC', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm
                            subst m; obtain ⟨suf, hSuf⟩ := ihP _ _ _ _ hr
                            exact ⟨c' ++ suf, by simpa [List.append_assoc] using hSuf⟩
                          · simp [hC', throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hm
                    exact goP (ps.zip as') (accCode ++ c1) outCode (accKinds.push k1) outKinds hFoldRest
                  obtain ⟨tailCode, hOutTail⟩ := hPrefix
                  obtain ⟨remCode, hRemEq, hRemEmit⟩ := hEmit
                  have hRemSplit : remCode = c1 ++ tailCode :=
                    List.append_cancel_left (by rw [← hRemEq, hOutTail, List.append_assoc])
                  rw [hRemSplit] at hRemEmit
                  obtain ⟨p1, tailProg, hEmit1, hEmitTail, rfl⟩ := split_program hRemEmit
                  rw [List.append_assoc] at hCur
                  obtain ⟨c, hRelC, hAfter1⟩ := evalOne p a rv' bv t c1 k1 p1 (tailProg ++ rest)
                    (accCs.map fun c => physicalOfLane c.toLaneValue).reverse curTime
                    hComp1 hEmit1 hArgA hTyP hChkV (fun ht => hEr 0 p a rfl rfl (by rw [hTyP, ht])) hCur
                  have hStack1 : physicalOfLane c.toLaneValue ::
                      (accCs.map fun c => physicalOfLane c.toLaneValue).reverse =
                      ((accCs ++ [c]).map fun c => physicalOfLane c.toLaneValue).reverse := by
                    simp [List.map_append, List.reverse_append]
                  rw [hStack1] at hAfter1
                  obtain ⟨cs', bs', hLCs, hLBs, hEnvEq, hF2, hEnd⟩ :=
                    ih as' rvs'' (accCode ++ c1) outCode (accKinds.push k1) outKinds
                      ((p.fvarId, bv) :: accEnv) (accCs ++ [c]) tailProg (curTime + 1)
                      (by simpa using hL1) (by simpa using hL2) hMapRest hFoldRest
                      ⟨tailCode, hOutTail, hEmitTail⟩ hBRest
                      (fun j p' a' hp ha => hEr (j + 1) p' a' hp ha) hAfter1
                  refine ⟨c :: cs', bv :: bs', by simp [hLCs], by simp [hLBs], ?_, .cons hRelC hF2, ?_⟩
                  · rw [hEnvEq]; simp [Spec.RC.pairs, List.reverse_cons, List.append_assoc]
                  · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hEnd
                · simp [hCompat, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hMid
  have hLsEq : { ls with values := (([] : List ConcreteValue).map
      fun c => physicalOfLane c.toLaneValue).reverse } = ls := by
    cases ls; simp only at hEmpty; subst hEmpty; rfl
  have hAt0 : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running { ls with values := (([] : List ConcreteValue).map
        fun c => physicalOfLane c.toLaneValue).reverse } (argProg ++ rest), frames⟩ := by
    rw [hLsEq]; exact hAt
  have hArgsComp' : (calleeDecl.params.toList.zip args.toList).foldlM
      (fun (acc : List Instruction × Array AbiKind) pair => do
        let expected ← checkedDeclarationParamKind ctx.program calleeDecl pair.fst
        let (argument, actual) ← compileDeclarationArgument ctx pair.fst pair.snd
        unless actual.leanCompatible expected do
          throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
        return (acc.1 ++ argument, acc.2.push actual)) ([], #[]) = .ok (argCode, argKinds) := by
    simpa [Array.toList_zip] using hArgsComp
  obtain ⟨cs, bs, hLCs, hLBs, hEnvEq, hF2, hEnd⟩ :=
    hStepList calleeDecl.params.toList args.toList rawVals.toList [] argCode #[] argKinds [] []
      argProg time (by simpa using hSizeArgs.symm) (by simpa using hSizeRaw) hMapList
      hArgsComp' ⟨argCode, rfl, hArgsEmit⟩ hBind
      (fun j p a hp ha => hErased j p a (by simpa using hp) (by simpa using ha)) hAt0
  have hTraceRel : TraceRel (SpecValueRel am) cs.toArray bs.toArray := by
    refine ⟨by simpa using hF2.length_eq, ?_⟩
    intro i hi1 hi2
    have hGet := (List.forall₂_iff_get.mp hF2).2 i (by simpa using hi1) (by simpa using hi2)
    simpa using hGet
  exact ⟨cs, bs, by simpa using hLCs, by simpa using hLBs, by simpa using hEnvEq, hTraceRel,
    by simpa using hEnd⟩

/-- Generalized multi-frame direct call entry working under arbitrary `callerCtx`,
arbitrary `caches`, and arbitrary `closureCands`. -/
theorem directCall_enter_general
    {mod : Spec.Module} {art : HostedArtifact}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {callerCtx : Fir.Wasm.Context} {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
    {tail : Spec.Code} {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    {calleeTy : ImpureType} {letTy : ImpureType}
    {code : List Instruction} {program outer : Wasm.Program}
    {sc : Spec.Scope .bits32} {am : AddrMap} {ls : Wasm.Locals}
    {rt : Spec.Runtime .bits32} {sFrames : List (Spec.Frame .bits32)}
    {rawVals : Array (Spec.Value .bits32)} {calleeEnv : Spec.Env .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {env : Wasm.HostEnv Host} {initial : StructuredWasmState Host}
    {store : Wasm.Store Host} {wFrames : List StructuredWasmFrame} {time : Nat}
    (hCtxProg : callerCtx.program = mod.program)
    (hEntry : GeneralInternalFuncEntry mod art caches closureCands calleeDecl calleeBody)
    (hValue : d.value = .fap callee args)
    (hNonempty : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hDeclName : calleeDecl.name = callee)
    (hRegular : (mod.metaOf callee).initClass = .regular)
    (hCalleeCode : calleeDecl.value = .code calleeBody)
    (hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy)
    (hLetTy : ImpureType.ofExpr? d.type = some letTy)
    (hUniqueCallee : (calleeDecl.params.toList.map fun p => p.fvarId.name).Nodup)
    (hCompiled : compileCode callerCtx (.let d tail) = .ok code)
    (hEmitted : instructions art.symbolic callerFn callerLabels code = .ok program)
    (hImage : LocalImage am sc (fun _ => True) callerFn ls)
    (hEmpty : ls.values = [])
    (hRaw : args.mapM sc.arg = .ok rawVals)
    (hPlain : ∀ p ∈ calleeDecl.params, erasedOnlyParameter mod.program calleeDecl p = false)
    (hBind : Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv)
    (hErased : ∀ (i : Nat) p a,
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → sc.arg a = .ok .erased)
    (hAt : atTime (returnMachine cache trap art.adapted.wasmModule env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ (argCode restCode : List Instruction) (argKinds : Array AbiKind)
      (restProg : Wasm.Program) (yIdx : Nat) (calleeLs callerLsAtCall : Wasm.Locals),
      compileDeclarationArguments callerCtx calleeDecl args = .ok (argCode, argKinds) ∧
      compileCode callerCtx tail = .ok restCode ∧
      code = argCode ++ [.call (.declaration callee), .localSet d.fvarId] ++ restCode ∧
      instructions art.symbolic callerFn callerLabels restCode = .ok restProg ∧
      findFVar? (callerFn.params.toList ++ callerFn.locals.toList) d.fvarId = some yIdx ∧
      Nonempty (LocalImage am sc (fun _ => True) callerFn callerLsAtCall) ∧
      Nonempty (LocalImage am { env := calleeEnv, result := some calleeTy } (fun _ => True)
        hEntry.fnSym calleeLs) ∧
      calleeLs.values = [] ∧
      KindSound (hEntry.fnSym.params.toList ++ hEntry.fnSym.locals.toList)
        { env := calleeEnv, result := some calleeTy } ∧
      (∀ (oracle : Spec.ExternalOracle .bits32),
        Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc (.let d tail), sFrames, rt⟩ =
          .inr ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ ∧
        Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ =
          .inr ⟨.code { env := calleeEnv, result := some calleeTy } calleeBody,
            .bind sc d.fvarId letTy tail :: sFrames, rt⟩) ∧
      atTime (returnMachine cache trap art.adapted.wasmModule env) initial
        (time + calleeDecl.params.size + 1) =
        .inr ⟨store, .running calleeLs (hEntry.calleeProg ++ functionTerminal art.symbolic hEntry.fnSym),
          .call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ outer)) :: wFrames⟩ := by
  obtain ⟨calleeDecl', argCode, argKinds, restCode, hFind', hArgsComp, hRestComp, hCodeEq⟩ :=
    directCall_lowered hValue hNonempty hCompiled
  rw [hCtxProg] at hFind'
  have hSameDecl : calleeDecl' = calleeDecl := Option.some.inj (hFind'.symm.trans hFind)
  subst calleeDecl'
  have hEmitAssoc : instructions art.symbolic callerFn callerLabels
      (argCode ++ ([.call (.declaration callee), .localSet d.fvarId] ++ restCode)) = .ok program := by
    simpa [List.append_assoc, hCodeEq] using hEmitted
  obtain ⟨argProg, afterArgs, hArgsEmit, hAfterEmit, rfl⟩ := split_program hEmitAssoc
  obtain ⟨callSetProg, restProg, hCallSetEmit, hRestEmit, rfl⟩ := split_program hAfterEmit
  have hCallId : callIndex? art.symbolic (.declaration callee) =
      some (art.symbolic.imports.size + hEntry.idx) := by
    rw [← hDeclName]; exact hEntry.callId
  have hCallSetShape : ∃ yIdx,
      findFVar? (callerFn.params.toList ++ callerFn.locals.toList) d.fvarId = some yIdx ∧
      callSetProg = [.call (art.symbolic.imports.size + hEntry.idx), .localSet yIdx] := by
    simp only [instructions, instruction, hCallId, Bind.bind, Except.bind, pure, Except.pure] at hCallSetEmit
    cases hY : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) d.fvarId with
    | none => simp [hY, throw, throwThe, MonadExceptOf.throw] at hCallSetEmit
    | some yIdx =>
        simp only [hY, Except.ok.injEq] at hCallSetEmit
        exact ⟨yIdx, rfl, hCallSetEmit.symm⟩
  obtain ⟨yIdx, hYSlot, rfl⟩ := hCallSetShape
  rw [List.append_assoc, List.append_assoc] at hAt
  obtain ⟨cs, bs, hLCs, hLBs, hEnvEq, hTraceRel, hAfterArgs⟩ :=
    directCall_eval_args_general hArgsComp hArgsEmit hImage hEmpty hRaw hBind hErased hAt
  let callerLsAtCall : Wasm.Locals :=
    { ls with values := (cs.map fun c => physicalOfLane c.toLaneValue).reverse }
  have hImpCount := adapt_preserves_import_count art.adaptedFromSource
  have hSubIdx : art.symbolic.imports.size + hEntry.idx - art.adapted.wasmModule.imports.length =
      hEntry.idx := by rw [hImpCount]; omega
  have hTakeArgs : (callerLsAtCall.values.take hEntry.fWasm.numParams).reverse =
      cs.map fun c => physicalOfLane c.toLaneValue := by
    have hLen : (cs.map fun c => physicalOfLane c.toLaneValue).reverse.length =
        hEntry.fWasm.numParams := by simp [hLCs, hEntry.numParams]
    simp only [callerLsAtCall, ← hLen, List.take_length, List.reverse_reverse]
  have hDropArgs : callerLsAtCall.values.drop hEntry.fWasm.numParams = [] := by
    have hLen : (cs.map fun c => physicalOfLane c.toLaneValue).reverse.length =
        hEntry.fWasm.numParams := by simp [hLCs, hEntry.numParams]
    simp only [callerLsAtCall, ← hLen, List.drop_length]
  let calleeLs : Wasm.Locals :=
    hEntry.fWasm.toLocals (cs.map fun c => physicalOfLane c.toLaneValue)
  have hAfterCall : atTime (returnMachine cache trap art.adapted.wasmModule env) initial
      (time + calleeDecl.params.size + 1) =
      .inr ⟨store, .running calleeLs (hEntry.calleeProg ++ functionTerminal art.symbolic hEntry.fnSym),
        .call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ outer)) :: wFrames⟩ := by
    rw [atTime_succ, hAfterArgs]
    change returnMachine cache trap art.adapted.wasmModule env (time + calleeDecl.params.size)
      ⟨store, .running callerLsAtCall
        (.call (art.symbolic.imports.size + hEntry.idx) :: .localSet yIdx :: (restProg ++ outer)),
        wFrames⟩ = _
    simp only [returnMachine, targetStepWithTerminal, hEntry.noWasmImport, hSubIdx, hEntry.funcAt,
      hTakeArgs, hDropArgs, hEntry.resultsLen, hEntry.bodyEq, calleeLs]
  have hCallerAtCallImg : LocalImage am sc (fun _ => True) callerFn callerLsAtCall :=
    { locals := hImage.locals, shape := hImage.shape, reads := hImage.reads, physical := hImage.physical }
  have hCalleeImg : Nonempty (LocalImage am { env := calleeEnv, result := some calleeTy }
      (fun _ => True) hEntry.fnSym calleeLs) := by
    rw [hEnvEq]
    exact callee_entry_locals hEntry.paramOrder hUniqueCallee hLBs hTraceRel hEntry.adaptedFn
  have hCalleeKind : KindSound (hEntry.fnSym.params.toList ++ hEntry.fnSym.locals.toList)
      { env := calleeEnv, result := some calleeTy } :=
    lowerDeclWithClosureCandidates_param_kindSound (ty := calleeTy) hUniqueCallee hCalleeCode
      hEntry.lowered hPlain hBind
  have hRawNonempty : rawVals.isEmpty = false := by
    have hMapList : args.toList.mapM sc.arg = .ok rawVals.toList := by
      rw [Array.mapM_eq_mapM_toList] at hRaw
      cases hL : args.toList.mapM sc.arg with
      | error _ => simp [hL] at hRaw
      | ok zs => simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hRaw; subst rawVals; simp
    have hSz1 : args.size = rawVals.size := by
      have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
          xs.mapM sc.arg = .ok ys → xs.length = ys.length := by
        intro xs; induction xs with
        | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
        | cons _ _ ih =>
            intro ys h; rw [List.mapM_cons] at h
            obtain ⟨_, _, h⟩ := bind_success h
            obtain ⟨vs, hVs, hEq⟩ := bind_success h
            simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst ys; simp [ih vs hVs]
      simpa using go args.toList rawVals.toList hMapList
    simpa [Array.isEmpty, ← hSz1] using hNonempty
  refine ⟨argCode, restCode, argKinds, restProg, yIdx, calleeLs, callerLsAtCall,
    hArgsComp, hRestComp, hCodeEq, hRestEmit, hYSlot, ⟨hCallerAtCallImg⟩, hCalleeImg, rfl,
    hCalleeKind, ?_, hAfterCall⟩
  intro oracle
  constructor
  · simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, hLetTy, Spec.need,
      hValue, hRaw, Bind.bind, Except.bind, pure, Except.pure]
  · simp [Spec.step, Spec.advance, Spec.invoke, hFind, hBind, hCalleeTy, hRegular,
      hRawNonempty, hCalleeCode, Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]

/-! ## 8. Trace-general `Spec` monotonicity, prefix, and world lemmas -/

theorem spec_atTime_trace_prefix {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st0 : Spec.State .bits32}
    {n m : Nat} {sn sm : Spec.State .bits32}
    (hLe : n ≤ m)
    (hAtN : Spec.atTime mod policy oracle st0 n = .inr sn)
    (hAtM : Spec.atTime mod policy oracle st0 m = .inr sm) :
    sn.rt.trace.size ≤ sm.rt.trace.size ∧
    (∀ i, i < sn.rt.trace.size → sm.rt.trace[i]? = sn.rt.trace[i]?) ∧
    (Spec.publicTrace mod sn.rt.trace).size ≤ (Spec.publicTrace mod sm.rt.trace).size ∧
    (∀ i, i < (Spec.publicTrace mod sn.rt.trace).size →
      (Spec.publicTrace mod sm.rt.trace)[i]? = (Spec.publicTrace mod sn.rt.trace)[i]?) ∧
    ((Spec.publicTrace mod sm.rt.trace).size = (Spec.publicTrace mod sn.rt.trace).size →
      sm.rt.world = sn.rt.world) := by
  induction hLe generalizing sm with
  | refl =>
      rw [hAtN] at hAtM; cases hAtM
      exact ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, fun _ => rfl⟩
  | @step k hLeK ih =>
      rw [Spec.atTime] at hAtM
      cases hPrev : Spec.atTime mod policy oracle st0 k with
      | inl _ => rw [hPrev] at hAtM; cases hAtM
      | inr sk =>
          rw [hPrev] at hAtM
          obtain ⟨hTrSz, hTrAt, hPubSz, hPubAt, hW⟩ := ih hPrev
          rcases Spec.step_records hAtM with ⟨hTrEq, hWEq⟩ | ⟨e, hPush, _⟩
          · rw [hTrEq]
            refine ⟨hTrSz, hTrAt, hPubSz, hPubAt, fun hEq => hWEq.trans (hW hEq)⟩
          · have hPubPush : Spec.publicTrace mod sm.rt.trace =
                if Spec.isPublic mod e then (Spec.publicTrace mod sk.rt.trace).push e
                else Spec.publicTrace mod sk.rt.trace := by
              unfold Spec.publicTrace; rw [hPush, Array.filter_push]
            refine ⟨by rw [hPush, Array.size_push]; omega, fun i hi => ?_, ?_, ?_, ?_⟩
            · rw [hPush, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hTrSz))]
              exact hTrAt i hi
            · rw [hPubPush]
              split
              · rw [Array.size_push]; omega
              · exact hPubSz
            · intro i hi
              rw [hPubPush]
              split
              · rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPubSz))]
                exact hPubAt i hi
              · exact hPubAt i hi
            · intro hSamePub
              rw [hPubPush] at hSamePub
              by_cases hPubE : Spec.isPublic mod e = true
              · simp only [hPubE, ↓reduceIte, Array.size_push] at hSamePub; omega
              · have hPrivE : Spec.isPublic mod e = false := by
                  cases h : Spec.isPublic mod e <;> simp_all
                simp only [hPrivE, Bool.false_eq_true, ↓reduceIte] at hSamePub
                have hStepW := (Spec.step_private_world hAtM hPush hPrivE).symm
                exact hStepW.trans (hW hSamePub)

end FirTalos.HostedSteps
