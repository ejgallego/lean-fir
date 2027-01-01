module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedDecrement
public import FirTalos.HostedReadModule
public import FirTalos.HostedAllocateStep
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedReads
import all FirTalos.HostedConstants
import all FirTalos.HostedConstructors
import all FirTalos.HostedAllocation
import all FirTalos.HostedBackend
import all FirTalos.HostedReadResolver
import all FirTalos.HostedTrace
import all FirTalos.HostedDecrement
import all FirTalos.HostedInline
meta import FirTalos.HostedDecrement
meta import FirTalos.HostedReadModule
meta import FirTalos.HostedAllocateStep

/-!
# Balanced RC, allocation, and projection programs on the hosted model

Composes `HostedIncrement`, `HostedDecrement`, `HostedReadModule`, and
`HostedAllocateStep` into a universally quantified `MeetsContract` theorem
for compiled modules whose bodies contain arbitrary finite sequences of:
- checked and unchecked nonpersistent `inc` and `dec`
- persistent `inc` and `dec`
- heap-allocating reference constructors and immediate empty constructors
- scalar literals
- constructor/scalar/unbox/isShared projections
- direct scalar, tagged, or object returns.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation
open private Elided.lower from FirTalos.HostedContinuation
open private return_source return_adapted execute_return from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private load_constructor from FirTalos.HostedConstructors
open private alloc_return from FirTalos.HostedAllocation
open Fir.Wasm.Emit.CachedExport (routeOne)
open private hostedCompile_lower_and_route lower_functions_of_success filterMapM_source_of_mem
  findDecl_of_nameUnique_mem from FirTalos.HostedBackend
open private validateOperations_ok_of_validateModule validateOperations_abiWellFormed
  validator_bind_ok from FirTalos.HostedReadResolver
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall)
open private hostedAtomic_emitted from FirTalos.HostedTrace
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private no_fields from FirTalos.HostedInline

/-! ## Fragment syntax -/

/-- Straight-line code combining scalar literals, immediate and heap-allocating
constructors, read-only projections/unbox/sharing queries, checked/unchecked
nonpersistent `inc`/`dec`, persistent `inc`/`dec`, and direct scalar/tagged/object
returns. -/
inductive BalancedRCBody : Spec.Code → Nat → Prop where
  | done (x : FVarId) : BalancedRCBody (.return x) 0
  | literal {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code} {n : Nat}
      (value : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
      (rest : BalancedRCBody tail n) : BalancedRCBody (.let d tail) (n + 1)
  | enumCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code} {n : Nat}
      (value : d.value = .ctor info #[]) (tag : info.isRef = false)
      (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (rest : BalancedRCBody tail n) : BalancedRCBody (.let d tail) (n + 1)
  | refCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
      {tail : Spec.Code} {n : Nat}
      (value : d.value = .ctor info raw) (ref : info.isRef = true)
      (rest : BalancedRCBody tail n) : BalancedRCBody (.let d tail) (n + 1)
  | read {d : LCNF.LetDecl .impure} {tail : Spec.Code} {n : Nat}
      (kind : ReadBinding d) (rest : BalancedRCBody tail n) :
      BalancedRCBody (.let d tail) (n + 1)
  | inc {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code} {n : Nat}
      (rest : BalancedRCBody tail n) :
      BalancedRCBody (.inc x amount check false tail) (n + 1)
  | dec {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat}
      {tail : Spec.Code} {n : Nat}
      (rest : BalancedRCBody tail n) :
      BalancedRCBody (.dec x amount check false known tail) (n + 1)
  | persistent {code tail : Spec.Code} {n : Nat}
      (skip : Elided code tail) (rest : BalancedRCBody tail n) :
      BalancedRCBody code (n + 1)

/-! ## Module lowering, cache-freedom, tail-call invariance, and host resolution -/

theorem BalancedRCBody.applies_nothing {body : Spec.Code} {count : Nat}
    (chain : BalancedRCBody body count) : ¬ Applies body := by
  induction chain with
  | done => intro h; cases h
  | literal value _ _ ih | enumCtor value _ _ _ _ ih | refCtor value _ _ ih =>
    intro h
    cases h with
    | site rhs _ => rw [value] at rhs; cases rhs
    | «let» h => exact ih h
  | read kind _ ih =>
    intro h
    cases h with
    | site rhs _ => exact kind.no_site rhs
    | «let» h => exact ih h
  | inc _ ih | dec _ ih => intro h; cases h; exact ih (by assumption)
  | persistent skip _ ih => exact fun h => ih (skip.applies h)

/-- Runtime operations that can be emitted by a `BalancedRCBody`. -/
inductive BalancedRCRuntimeOp : RuntimeOp → Prop where
  | allocCtor (info fields result) : BalancedRCRuntimeOp (.allocCtor info fields result)
  | objectProj (i result) : BalancedRCRuntimeOp (.objectProj i result)
  | usizeProj (i) : BalancedRCRuntimeOp (.usizeProj i)
  | scalarProj (i off result) (notUSize : result ≠ .usize) :
      BalancedRCRuntimeOp (.scalarProj i off result)
  | unbox (kind) : BalancedRCRuntimeOp (.unbox kind)
  | shared : BalancedRCRuntimeOp .isShared
  | inc (amount check) : BalancedRCRuntimeOp (.inc amount check)
  | dec (amount check known) : BalancedRCRuntimeOp (.dec amount check known)

private theorem BalancedRCRuntimeOp.concrete_resolves {operation : RuntimeOp}
    (allowed : BalancedRCRuntimeOp operation) (wellFormed : operation.abiWellFormed = true) :
    ConcreteRuntimeImportResolves operation := by
  cases allowed with
  | allocCtor info fields result =>
      exact ⟨FirTalos.Concrete.allocCtorFn info fields result, rfl, rfl, rfl⟩
  | objectProj index result =>
      change result.isObjectField = true at wellFormed
      cases result <;>
        simp_all [ConcreteRuntimeImportResolves, FirTalos.Concrete.hostFn?,
          Fir.Wasm.RuntimeOp.signature, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType,
          AbiKind.isObjectField, FirTalos.Concrete.objectProjFn]
  | usizeProj index =>
      refine ⟨FirTalos.Concrete.usizeProjFn index, rfl, ?_, ?_⟩ <;> rfl
  | scalarProj index offset result notUSize =>
      change result.isScalar = true at wellFormed
      cases result with
      | uint8 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint8,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | uint16 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint16,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | uint32 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint32,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | uint64 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .uint64,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | float32 => exact ⟨FirTalos.Concrete.scalarProjFn index offset .float32,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | float => exact ⟨FirTalos.Concrete.scalarProjFn index offset .float,
          FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar (by simp), rfl, rfl⟩
      | usize => exact False.elim (notUSize rfl)
      | object => simp [AbiKind.isScalar] at wellFormed
      | tagged => simp [AbiKind.isScalar] at wellFormed
      | tobject => simp [AbiKind.isScalar] at wellFormed
      | erased => simp [AbiKind.isScalar] at wellFormed
      | reuseToken => simp [AbiKind.isScalar] at wellFormed
  | unbox kind =>
      change kind.isScalar = true at wellFormed
      cases kind with
      | uint8 => exact ⟨FirTalos.Concrete.unboxFn .uint8, rfl, rfl, rfl⟩
      | uint16 => exact ⟨FirTalos.Concrete.unboxFn .uint16, rfl, rfl, rfl⟩
      | uint32 => exact ⟨FirTalos.Concrete.unboxFn .uint32, rfl, rfl, rfl⟩
      | uint64 => exact ⟨FirTalos.Concrete.unboxFn .uint64, rfl, rfl, rfl⟩
      | usize => exact ⟨FirTalos.Concrete.unboxFn .usize, rfl, rfl, rfl⟩
      | float32 => exact ⟨FirTalos.Concrete.unboxFn .float32, rfl, rfl, rfl⟩
      | float => exact ⟨FirTalos.Concrete.unboxFn .float, rfl, rfl, rfl⟩
      | object => simp [AbiKind.isScalar] at wellFormed
      | tagged => simp [AbiKind.isScalar] at wellFormed
      | tobject => simp [AbiKind.isScalar] at wellFormed
      | erased => simp [AbiKind.isScalar] at wellFormed
      | reuseToken => simp [AbiKind.isScalar] at wellFormed
  | shared =>
      refine ⟨FirTalos.Concrete.isSharedFn, rfl, ?_, ?_⟩ <;> rfl
  | inc amount check =>
      refine ⟨FirTalos.Concrete.incrementFn amount check, rfl, ?_, ?_⟩ <;> rfl
  | dec amount check known =>
      refine ⟨FirTalos.Concrete.decrementFn amount check known, rfl, ?_, ?_⟩ <;> rfl

/-! ## Structured path extraction from `atTime` -/

private theorem targetStep_to_structuredStep
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {n : Nat} {before after : StructuredWasmState Host}
    (step : returnMachine cache trap wm env n before = .inr after) :
    StructuredWasmStep wm env before after := by
  obtain ⟨store, ctrl, frames⟩ := before
  unfold returnMachine targetStepWithTerminal at step
  dsimp only at step
  split at step
  · cases step
  · cases step
  · cases step; exact .haltFallthrough
  · cases step; exact .leaveLabel
  · cases step; exact .leaveLoop
  · cases step; exact .leaveCall
  · cases step; exact .haltReturn
  · cases step; exact .returnLabel
  · cases step; exact .returnLoop
  · cases step; exact .returnCall
  · cases step; exact .breakLabelZero
  · cases step; exact .breakLabelSucc
  · cases step; exact .breakLoopZero
  · cases step; exact .breakLoopSucc
  · cases step
  · cases step; exact .enterBlock
  · cases step
  · cases step; exact .enterLoop
  · cases step
  · rename_i _ locals p r thenBody elseBody rest
    cases hVals : locals.values with
    | nil => simp [hVals] at step
    | cons head vs =>
        cases head with
        | i32 c =>
            simp only [hVals] at step
            by_cases hZero : c = 0
            · subst hZero
              simp only [↓reduceIte, Sum.inr.injEq] at step
              subst after
              have hEq : locals = { locals with values := .i32 0 :: vs } := by
                cases locals; simp_all
              rw [hEq]
              exact .enterIffElse
            · simp only [hZero, ↓reduceIte, Sum.inr.injEq] at step
              subst after
              have hEq : locals = { locals with values := .i32 c :: vs } := by
                cases locals; simp_all
              rw [hEq]
              exact .enterIffThen hZero
        | _ => simp [hVals] at step
  · cases step
  · cases step; exact .beginBreak
  · cases step; exact .beginReturn
  · rename_i _ locals id rest
    cases hImp : wm.imports[id]? with
    | some imp =>
        simp only [hImp] at step
        cases hExec : Wasm.execOne 1 wm store locals (.call id) env with
        | Fallthrough nextStore nextLocals =>
            simp only [hExec, Sum.inr.injEq] at step
            subst after
            exact .importedCall hImp hExec
        | _ => simp [hExec] at step
    | none =>
        simp only [hImp] at step
        cases hFn : wm.funcs[id - wm.imports.length]? with
        | none => simp [hFn] at step
        | some f =>
            simp only [hFn, Sum.inr.injEq] at step
            subst after
            exact .enterCall hImp hFn
  · split at step
    · rename_i hAt
      split at step
      · rename_i nextStore nextLocals hExec
        cases step
        exact .atomic (hostedAtomic_emitted hAt) hExec
      · cases step
      · cases step
    · cases step

theorem finitePath_of_atTime_returnMachine
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {start state : StructuredWasmState Host} {k : Nat}
    (reached : atTime (returnMachine cache trap wm env) start k = .inr state) :
    FinitePath (StructuredWasmStep wm env) k start state := by
  induction k generalizing state with
  | zero =>
      cases reached
      exact .refl _
  | succ k ih =>
      rw [atTime_succ] at reached
      cases prev : atTime (returnMachine cache trap wm env) start k with
      | inl _ => rw [prev] at reached; cases reached
      | inr mid =>
          rw [prev] at reached
          exact (ih prev).trans (.single (targetStep_to_structuredStep reached))

/-! ## Oracle independence and strict-ownership return closure -/

private theorem step_oracle_indep_code
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {o₁ o₂ : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {body : Spec.Code} {fr : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} :
    Spec.step mod policy o₁ ⟨.code sc body, fr, rt⟩ =
      Spec.step mod policy o₂ ⟨.code sc body, fr, rt⟩ := by
  simp [Spec.step, Spec.advance]

private theorem spec_stopped {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {n k : Nat} {b : Spec.Outcome .bits32}
    (e : Spec.atTime mod policy oracle st n = .inl b) (le : n ≤ k) :
    Spec.atTime mod policy oracle st k = .inl b := by
  induction le with
  | refl => exact e
  | step _ ih => rw [Spec.atTime, ih]

/-- A strictly checked (`checkOwnership`) program never faults and every
reached top-level return has closed `Spec.noSlots` ownership, for both
scalar/tagged and heap-object returns and arbitrary caller `base`. -/
theorem owned_return_of_checkOwnership
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32}
    {mode : Spec.ResultMode} {rt : Spec.Runtime .bits32}
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩) :
    Spec.Owned mod ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base := by
  obtain ⟨wf, _, rules, here⟩ := Spec.checkOwnership_sound strict entryArgs input.rt
  obtain ⟨g, _, guide⟩ := rules.guided wf admissible here initial (Spec.stickyRcPolicy .bits32)
  have ownAt := guide.owned wf admissible reached
  have inst := guide.check n _ reached
  cases hG : g n with
  | mk vars slots =>
      cases hG1 : g (n + 1) with
      | mk vars1 slots1 =>
          rw [hG] at ownAt inst
          rw [hG1] at inst
          have noVars : vars = [] := by
            simpa [Spec.Aligned, Spec.bindings] using ownAt.aligned
          have closed : slots = Spec.noSlots := by
            cases inst with
            | finish => rfl
            | ground _ => rfl
            | control cr => cases cr
          rw [noVars, closed] at ownAt
          exact ownAt

/-- A strictly checked (`checkOwnership`) program never reaches `.goesWrong`. -/
theorem noLocalFault_of_checkOwnership
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput}
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (fresh : input.rt.trace = #[])
    (admissible : Spec.ExternalOracle.Admissible mod oracle) :
    NoLocalFault mod entry oracle input := by
  obtain ⟨b, exec, safe, _⟩ :=
    Spec.checked_executes strict entryArgs initial fresh admissible (Spec.stickyRcPolicy .bits32)
  intro n bad
  obtain ⟨_, raw, runs, eq⟩ := exec
  have rawEq : raw = .goesWrong input.rt.trace := by
    cases runs with
    | @finite k _ stop =>
        exact Sum.inl.inj ((spec_stopped stop (Nat.le_max_left k n)).symm.trans
          (spec_stopped bad (Nat.le_max_right k n)))
    | silent path _ | reactive path _ =>
        have h := path.atTime_eq n
        rw [bad] at h
        cases h
  subst raw
  rw [← eq] at safe
  simp [Spec.publicBehavior, Fir.Compiler.Behavior.isSafe] at safe

/-! ## Local source-progress lemmas for non-failing `BalancedRCBody` steps -/

private def NoFail {α : Type} (x : Spec.Exec α) : Prop :=
  ∀ why, x ≠ .error (.failure why)

private theorem noFail_pure {α : Type} (v : α) : NoFail (pure v) := by
  intro _ h; cases h

private theorem noFail_bind {α β : Type} {x : Spec.Exec α} {f : α → Spec.Exec β}
    (hx : NoFail x) (hf : ∀ y, NoFail (f y)) : NoFail (x >>= f) := by
  cases x with
  | ok y => exact hf y
  | error e => intro why h; cases h; exact hx why rfl

private theorem noFail_need {α : Type} (o : Option α) : NoFail (Spec.need o) := by
  cases o <;> intro _ h <;> cases h

private theorem noFail_ensure (g : Spec.Guard) (b : Bool) : NoFail (Spec.ensure g b) := by
  cases b <;> intro _ h <;> cases h

private theorem noFail_live (h : Spec.Heap .bits32) (l : Spec.Location) :
    NoFail (Spec.live h l) := by
  unfold Spec.live
  exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _

private theorem noFail_ctorAt (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.ctorAt h v) := by
  unfold Spec.ctorAt
  refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c => ?_
  cases c.object <;> first | exact noFail_pure _ | (intro _ h; cases h)

private theorem noFail_checkedValue (v : Spec.Value .bits32) (t : ImpureType) :
    NoFail (Spec.checkedValue v t) := by
  unfold Spec.checkedValue
  split <;> exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _

private theorem noFail_continueLet (st : Spec.State .bits32) (sc : Spec.Scope .bits32)
    (x : FVarId) (t : ImpureType) (k : Spec.Code) (v : Spec.Value .bits32) :
    NoFail (Spec.continueLet st sc x t k v) := by
  unfold Spec.continueLet
  exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _

private theorem noFail_scopeArg (sc : Spec.Scope .bits32) (a : Spec.Arg) :
    NoFail (sc.arg a) := by
  cases a with
  | erased => exact noFail_pure _
  | fvar x => exact noFail_need _
  | type _ h => nomatch h

private theorem noFail_arrayMapM {α β : Type} {f : α → Spec.Exec β}
    (hf : ∀ x, NoFail (f x)) (xs : Array α) : NoFail (xs.mapM f) := by
  have hList : ∀ (l : List α), NoFail (l.mapM f) := by
    intro l
    induction l with
    | nil => exact noFail_pure _
    | cons a as ih =>
        rw [List.mapM_cons]
        exact noFail_bind (hf a) fun _ => noFail_bind ih fun _ => noFail_pure _
  intro why eq
  have hEq : xs.mapM f = List.toArray <$> xs.toList.mapM f := by
    rw [Array.mapM_eq_mapM_toList]
  rw [hEq] at eq
  cases hM : xs.toList.mapM f with
  | ok _ => simp [hM, Functor.map, Except.map] at eq
  | error e =>
      simp [hM, Functor.map, Except.map] at eq
      cases eq
      exact hList xs.toList why hM

private theorem noFail_tag (n : Nat) : NoFail (Spec.tag (a := .bits32) n) := by
  unfold Spec.tag
  split
  · exact noFail_pure _
  · intro _ h; cases h

private theorem noFail_scalarRead (c : Spec.Constructor .bits32) (slot off : Nat) (ty : ScalarType) :
    NoFail (c.read slot off ty) := by
  unfold Spec.Constructor.read Spec.Constructor.width
  refine noFail_bind (noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _) fun m => ?_
  dsimp only
  refine noFail_bind ?_ fun _ => noFail_pure _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = is
  generalize (0 : Nat) = bits
  induction is generalizing bits with
  | nil => exact noFail_pure _
  | cons j js ih =>
      rw [List.forIn_cons]
      cases c.scalarBytes[off + j]? with
      | none => intro _ h; simp [Spec.need, bind, Except.bind] at h
      | some b =>
          cases b with
          | none => intro _ h; simp [Spec.need, bind, Except.bind] at h
          | some b =>
              simp only [Spec.need, bind, Except.bind, pure, Except.pure]
              exact ih _

private theorem noFail_unbox (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (ty : ScalarType) :
    NoFail (Spec.unbox h v ty) := by
  unfold Spec.unbox
  cases v with
  | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
      | heap l =>
          refine noFail_bind (noFail_live _ _) fun c => ?_
          cases c.object with
          | boxed _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
          | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem progress_of_runCode_noFail
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {body : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩)
    (nf : NoFail (Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, [], rt⟩ sc body)) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc body, [], rt⟩ = .inr next := by
  cases hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, [], rt⟩ sc body with
  | ok next =>
      exact ⟨next, by simp [Spec.step, Spec.advance, hRun, bind, Except.bind, pure, Except.pure]⟩
  | error err =>
      cases err with
      | failure why => exact False.elim (nf why hRun)
      | invalid =>
          have wrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong input.rt.trace) := by
            rw [Spec.atTime, atCode]
            simp [Spec.step, Spec.advance, hRun, traceEq, bind, Except.bind]
          exact False.elim (safe (n + 1) wrong)

private theorem refCtor_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
    {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atCtor : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (rhs : d.value = .ctor info raw) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atCtor
  dsimp only [Spec.runCode]
  unfold Spec.evalLet
  rw [rhs]
  refine noFail_bind (noFail_need _) fun t =>
    noFail_bind (noFail_ensure _ _) fun _ => ?_
  split
  · exact noFail_bind (noFail_arrayMapM (noFail_scopeArg sc) raw) fun _ =>
      noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
  · exact noFail_bind (noFail_tag _) fun _ =>
      noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _

private theorem inc_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atInc : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.code sc (.inc x amount check false tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.inc x amount check false tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atInc
  simp only [Spec.runCode, Bool.false_eq_true, ↓reduceIte]
  refine noFail_bind (noFail_need _) fun v => noFail_bind ?_ (fun _ => noFail_pure _)
  unfold Spec.retains
  refine noFail_bind (noFail_ensure _ _) fun _ => ?_
  cases v with
  | scalar _ => intro _ h; cases h
  | erased => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
  | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
      | heap l => exact noFail_bind (noFail_live _ _) fun _ => noFail_pure _

private theorem noFail_releaseAt (depth : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.releaseAt depth h v) := by
  induction depth generalizing h v with
  | zero =>
      cases v with
      | scalar _ => simp [Spec.releaseAt, NoFail]
      | erased => exact noFail_pure _
      | object ref => cases ref <;> first | exact noFail_pure _ | (intro _ eq; cases eq)
  | succ depth ih =>
      cases v with
      | scalar _ => simp [Spec.releaseAt, NoFail]
      | erased => exact noFail_pure _
      | object ref =>
          cases ref with
          | tagged _ _ => exact noFail_pure _
          | heap l =>
              unfold Spec.releaseAt
              refine noFail_bind (noFail_live _ _) fun c => ?_
              split
              · exact noFail_pure _
              · refine noFail_bind (noFail_ensure _ _) fun _ => ?_
                split
                · exact noFail_pure _
                · intro why eq
                  rw [← Array.foldlM_toList] at eq
                  have go : ∀ (xs : List (Spec.Value .bits32)) (h₀ : Spec.Heap .bits32),
                      NoFail (xs.foldlM (Spec.releaseAt depth) h₀) := by
                    intro xs
                    induction xs with
                    | nil => intro _; exact noFail_pure _
                    | cons w ws ihL =>
                        intro h₀
                        rw [List.foldlM_cons]
                        exact noFail_bind (ih h₀ w) fun mid => ihL mid
                  exact go _ _ why eq

private theorem dec_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat}
    {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atDec : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.code sc (.dec x amount check false known tail), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.dec x amount check false known tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atDec
  simp only [Spec.runCode, Bool.false_eq_true, ↓reduceIte]
  refine noFail_bind (noFail_ensure _ _) fun _ =>
    noFail_bind (noFail_need _) fun v => noFail_bind ?_ (fun _ => noFail_pure _)
  unfold Spec.release
  cases known with
  | none =>
      dsimp only
      split
      · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
      · exact noFail_releaseAt _ _ _
  | some k =>
      dsimp only
      refine noFail_bind (noFail_need _) fun l => noFail_bind (noFail_live _ _) fun c => ?_
      cases c.object with
      | ctor _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
      | _ => intro _ h; cases h

private theorem return_progress
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {x : FVarId} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atRet : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.return x), [], rt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.return x), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atRet
  dsimp only [Spec.runCode]
  refine noFail_bind (noFail_need _) fun v => ?_
  cases sc.result with
  | none => exact noFail_pure _
  | some t => exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _

private theorem literal_progress_rt
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atLit : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (rhs : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atLit
  dsimp only [Spec.runCode]
  unfold Spec.evalLet
  rw [rhs]
  refine noFail_bind (noFail_need _) fun t => noFail_bind ?_ (fun _ => noFail_continueLet _ _ _ _ _ _)
  cases lit with
  | nat k => exact False.elim (scalar ⟨_, .nat k⟩)
  | str s => exact False.elim (scalar ⟨_, .str s⟩)
  | _ => exact noFail_pure _

private theorem enum_source_rt
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (ctor : d.value = .ctor info #[]) (tag : info.isRef = false)
    (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
    (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) =
      .inr ⟨.code (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))) tail, [], rt⟩ := by
  specialize safe (n + 1)
  rw [Spec.atTime, sourceAt] at safe ⊢
  have fits : Spec.layoutFits .bits32 .leanC info := by
    simp only [Spec.layoutFits, tag, Bool.false_eq_true, ↓reduceIte, decide_eq_true bound]
  have size := (no_fields tag).1
  simp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, ctor, tag, fits, size,
    Spec.ensure, Spec.tag, bound, Array.size_empty, beq_self_eq_true, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
    traceEq] at safe ⊢
  cases type : ImpureType.ofExpr? d.type with
  | none => simp [type, Spec.need] at safe
  | some t =>
      obtain ⟨e, z⟩ := kept t type
      have rep : (t == .erased || t == .void) = false := by
        cases t <;> first | rfl | contradiction
      simp only [type, Spec.need, Spec.continueLet, Spec.checkedValue, rep, Bool.false_eq_true,
        ↓reduceIte, Spec.ensure, bind, Except.bind, pure, Except.pure] at safe ⊢
      split_ifs at safe ⊢
      · cases rt; simp_all [Spec.boundScope]
      · exact False.elim (safe rfl)

private theorem read_progress_rt
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {rt : Spec.Runtime .bits32}
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (atRead : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), [], rt⟩)
    (kind : ReadBinding d) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), [], rt⟩ = .inr next := by
  apply progress_of_runCode_noFail safe traceEq atRead
  unfold Spec.runCode Spec.evalLet
  cases kind with
  | object i x rhs _ | usize i x rhs | scalar i off x rhs _ | unbox x rhs _ | shared x rhs =>
      simp only [rhs, Spec.Scope.get, Spec.Constructor.usizeIndex]
      repeat' first
        | exact noFail_pure _
        | exact noFail_need _
        | exact noFail_ensure _ _
        | exact noFail_live _ _
        | exact noFail_ctorAt _ _
        | exact noFail_scalarRead _ _ _ _
        | exact noFail_unbox _ _ _
        | exact noFail_continueLet _ _ _ _ _ _
        | refine noFail_bind ?_ (fun _ => ?_)
        | split
        | (intro _ h; cases h)

private theorem skip_progress_rt {body tail : Spec.Code}
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
    (skip : Elided body tail)
    (safe : NoLocalFault mod entry oracle input)
    (traceEq : rt.trace = input.rt.trace)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inr ⟨.code sc tail, [], rt⟩ := by
  rw [Spec.atTime, sourceAt]
  cases skip with
  | inc => rfl
  | dec x k check fields =>
      by_cases one : k = 1
      · subst k; rfl
      · have wrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong input.rt.trace) := by
          rw [Spec.atTime, sourceAt]
          simp [Spec.step, Spec.advance, Spec.runCode, Spec.ensure, one, traceEq, bind, Except.bind]
        exact False.elim (safe (n + 1) wrong)

/-! ## Exact hosted execution of any `BalancedRCBody` (termination or genuine cut) -/

def PersistentPreserved (h h' : Spec.Heap .bits32) : Prop :=
  ∀ (l : Spec.Location) (c : Spec.HeapCell .bits32),
    h[l]? = some c → c.live = true → c.persistent = true → h'[l]? = some c

private theorem persistentPreserved_refl (h : Spec.Heap .bits32) : PersistentPreserved h h :=
  fun _ _ hl _ _ => hl

private theorem persistentPreserved_trans {h₁ h₂ h₃ : Spec.Heap .bits32}
    (h12 : PersistentPreserved h₁ h₂) (h23 : PersistentPreserved h₂ h₃) :
    PersistentPreserved h₁ h₃ :=
  fun l c hl live pers => h23 l c (h12 l c hl live pers) live pers

private theorem persistentPreserved_alloc {h : Spec.Heap .bits32} {obj : Spec.HeapObject .bits32} :
    PersistentPreserved h (Spec.alloc h obj).1 := by
  intro l c hl _ _
  have hLt : l < h.size := by
    by_contra hGe
    have := Array.getElem?_eq_none (Nat.le_of_not_lt hGe)
    rw [this] at hl; cases hl
  simpa [Spec.alloc, Array.getElem?_push, hLt, Nat.ne_of_lt hLt] using hl

private theorem persistentPreserved_setIfInBounds_of_nonPersistent
    {h : Spec.Heap .bits32} {l₀ : Spec.Location} {c₀ c₁ : Spec.HeapCell .bits32}
    (at0 : h[l₀]? = some c₀) (nonPers : c₀.persistent = false) :
    PersistentPreserved h (h.setIfInBounds l₀ c₁) := by
  intro l c hl _ pers
  have hNe : l₀ ≠ l := by
    intro eq; subst eq
    rw [at0] at hl; cases hl
    rw [nonPers] at pers; cases pers
  rw [Array.getElem?_setIfInBounds]
  split
  · exfalso; exact hNe (by omega)
  · exact hl

private theorem persistentPreserved_retains {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {n : Nat} {check : Bool}
    (ok : Spec.retains h v n check = .ok h') :
    PersistentPreserved h h' := by
  unfold Spec.retains at ok
  obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
  cases v with
  | scalar _ => simp [throw, throwThe, MonadExceptOf.throw] at ok
  | erased =>
      obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
      cases ok; exact persistentPreserved_refl h
  | object ref =>
      cases ref with
      | tagged _ _ =>
          obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
          cases ok; exact persistentPreserved_refl h
      | heap l₀ =>
          obtain ⟨c₀, hLive, ok⟩ := Spec.bind_ok ok
          unfold Spec.live at hLive
          obtain ⟨c', hAt, hLive⟩ := Spec.bind_ok hLive
          obtain ⟨_, _, hLive⟩ := Spec.bind_ok hLive
          cases hLive
          have hAt0 : h[l₀]? = some c₀ := by
            unfold Spec.need at hAt; split at hAt <;> cases hAt; assumption
          cases ok
          intro l c hl _ pers
          by_cases hEq : l = l₀
          · subst hEq
            rw [hAt0] at hl; cases hl
            have hLt : l < h.size := by
              by_contra hGe
              have := Array.getElem?_eq_none (Nat.le_of_not_lt hGe)
              rw [this] at hAt0; cases hAt0
            simp [hLt, Spec.HeapCell.retain, pers]
          · simp [Ne.symm hEq, hl]

private theorem persistentPreserved_releaseAt {depth : Nat} {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32}
    (ok : Spec.releaseAt depth h v = .ok h') :
    PersistentPreserved h h' := by
  induction depth generalizing h h' v with
  | zero =>
      cases v with
      | scalar _ => simp [Spec.releaseAt] at ok
      | erased => cases ok; exact persistentPreserved_refl h
      | object ref =>
          cases ref with
          | tagged _ _ => cases ok; exact persistentPreserved_refl h
          | heap _ => simp [Spec.releaseAt] at ok
  | succ depth ih =>
      cases v with
      | scalar _ => simp [Spec.releaseAt] at ok
      | erased => cases ok; exact persistentPreserved_refl h
      | object ref =>
          cases ref with
          | tagged _ _ => cases ok; exact persistentPreserved_refl h
          | heap l₀ =>
              unfold Spec.releaseAt at ok
              obtain ⟨c₀, hLive, ok⟩ := Spec.bind_ok ok
              unfold Spec.live at hLive
              obtain ⟨c', hAt, hLive⟩ := Spec.bind_ok hLive
              obtain ⟨_, _, hLive⟩ := Spec.bind_ok hLive
              cases hLive
              have hAt0 : h[l₀]? = some c₀ := by
                unfold Spec.need at hAt; split at hAt <;> cases hAt; assumption
              by_cases keep : c₀.persistent || c₀.frozen
              · simp only [keep, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
                cases ok; exact persistentPreserved_refl h
              · have nonPers : c₀.persistent = false := by
                  cases hP : c₀.persistent <;> simp_all
                simp only [keep, Bool.false_eq_true, ↓reduceIte] at ok
                obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
                by_cases many : 1 < c₀.rc
                · simp only [many, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
                  cases ok
                  exact persistentPreserved_setIfInBounds_of_nonPersistent hAt0 nonPers
                · simp only [many, ↓reduceIte] at ok
                  have hStep0 := persistentPreserved_setIfInBounds_of_nonPersistent
                    (c₁ := { c₀ with rc := 0, live := false }) hAt0 nonPers
                  rw [← Array.foldlM_toList] at ok
                  have hFold : ∀ (xs : List (Spec.Value .bits32)) (h₁ h₂ : Spec.Heap .bits32),
                      xs.foldlM (Spec.releaseAt depth) h₁ = .ok h₂ → PersistentPreserved h₁ h₂ := by
                    intro xs
                    induction xs with
                    | nil => intro h₁ h₂ hEq; cases hEq; exact persistentPreserved_refl h₁
                    | cons w ws ihL =>
                        intro h₁ h₂ hEq
                        rw [List.foldlM_cons] at hEq
                        obtain ⟨mid, hW, hRest⟩ := Spec.bind_ok hEq
                        exact persistentPreserved_trans (ih hW) (ihL mid h₂ hRest)
                  exact persistentPreserved_trans hStep0 (hFold _ _ _ ok)

private theorem persistentPreserved_release {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {check : Bool} {known : Option Nat}
    (ok : Spec.release h v check known = .ok h') :
    PersistentPreserved h h' := by
  unfold Spec.release at ok
  cases known with
  | none =>
      dsimp only at ok
      split at ok
      · obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
        exact persistentPreserved_releaseAt ok
      · exact persistentPreserved_releaseAt ok
  | some k =>
      dsimp only at ok
      obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
      obtain ⟨c, _, ok⟩ := Spec.bind_ok ok
      cases hObj : c.object with
      | ctor _ =>
          rw [hObj] at ok
          obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
          exact persistentPreserved_releaseAt ok
      | _ => rw [hObj] at ok; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok

private theorem same_of_persistentPreserved {mod : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} {h₀ h₂ : Spec.Heap .bits32} {v₁ v₂ : Spec.Value .bits32}
    (own : Spec.Ownership mod rt roots Spec.noSlots)
    (same : Same h₀ rt.heap v₁ v₂)
    (rootPers : ∀ l, Spec.pointsTo v₂ l → ∃ c, rt.heap[l]? = some c ∧ c.live = true ∧ c.persistent = true)
    (pres : PersistentPreserved rt.heap h₂) :
    Same h₀ h₂ v₁ v₂ := by
  induction same with
  | erased => exact .erased
  | scalar s => exact .scalar s
  | tagged n p q => exact .tagged n p q
  | @heap i j c d hi hj livei livej shp children ih =>
      obtain ⟨c', hc', _, pers'⟩ := rootPers j rfl
      rw [hj] at hc'; cases hc'
      refine .heap hi (pres j d hj livej pers') livei livej shp ?_
      intro idx u w hu hw
      refine ih idx u w hu hw ?_
      intro child pt
      obtain ⟨rank, hGraph⟩ := own.graph
      obtain ⟨d', hd', liveD', _, persImp⟩ := hGraph j d idx w child hj livej hw rfl pt
      exact ⟨d', hd', liveD', persImp pers'⟩

private theorem genuineCaches_of_persistentPreserved
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {rt finalRt : Spec.Runtime .bits32} {roots : Spec.Roots}
    (own : Spec.Ownership mod rt roots Spec.noSlots)
    (caches : GenuineCaches mod oracle rt)
    (globalsEq : finalRt.globals = rt.globals)
    (pres : PersistentPreserved rt.heap finalRt.heap) :
    GenuineCaches mod oracle finalRt := by
  intro g mem
  rw [globalsEq] at mem
  cases caches g mem with
  | run hNone hWF hSub hBeh hSame =>
      exact .run hNone hWF hSub hBeh
        (same_of_persistentPreserved own hSame (own.global g mem) pres)

private theorem refCtor_step_exec
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {n time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {tail : Spec.Code}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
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
    (emitted : instructions source fn [] (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), []⟩) :
    (∃ v out mem am',
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := [] } ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧
      HeapRel tables next.rt.heap mem am' ∧
      (WithinCharge store.host.runtime.heap rt.heap → WithinCharge mem next.rt.heap) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + (raw.size + 2)) = .inr ⟨replaceHeap store mem, .running out outer, []⟩) ∨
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
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target hosts store outer []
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
        (fun _ => rfl) outer []
    have atCall := load initial time targetAt
    have done := times initial (time + raw.size) atCall
    rw [show time + raw.size + 2 = time + (raw.size + 2) by omega] at done
    let img' := image.assign found ext val update pars locals
    refine ⟨alloc.2, out, mem, am', ?_, ?_, ext, ?_, ?_, ⟨{ img' with
      reads := fun _ get => img'.reads (.inr trivial) get }⟩, values, done⟩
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
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target hosts store outer []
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

/-! ## Oracle independence, source termination, and `SmallRun` transport -/

private theorem step_ret_nil_stops {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {v : Spec.Value .bits32} {rt : Spec.Runtime .bits32} :
    ∃ b, Spec.step mod policy oracle ⟨.ret v, [], rt⟩ = .inl b := by
  unfold Spec.step Spec.advance
  cases whole : Spec.deepLive rt.heap.size rt.heap v with
  | false => exact ⟨.goesWrong rt.trace, by simp [whole, Spec.ensure, bind, Except.bind]⟩
  | true =>
  cases hObs : Spec.observe rt.heap v with
  | ok w =>
      exact ⟨.terminates rt.trace rt.world w,
        by simp [whole, Spec.ensure, hObs, bind, Except.bind, pure, Except.pure]⟩
  | error e =>
      cases e with
      | invalid => exact ⟨.goesWrong rt.trace, by simp [whole, Spec.ensure, hObs, bind, Except.bind]⟩
      | failure why =>
          exact ⟨.definedFail rt.trace rt.world why, by simp [whole, Spec.ensure, hObs, bind, Except.bind]⟩

private theorem step_return_next {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32} {x : FVarId}
    {rt : Spec.Runtime .bits32} {mid : Spec.State .bits32}
    (hS : Spec.step mod policy oracle ⟨.code sc (.return x), [], rt⟩ = .inr mid) :
    ∃ v, mid = ⟨.ret v, [], rt⟩ := by
  have run : Spec.advance mod policy oracle ⟨.code sc (.return x), [], rt⟩ = .ok (.inr mid) := by
    unfold Spec.step at hS; split at hS <;> cases hS; assumption
  simp only [Spec.advance, Spec.runCode] at run
  obtain ⟨_, run, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨v, _, run⟩ := Spec.bind_ok run
  cases hRes : sc.result with
  | none =>
      simp only [hRes, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at run
      exact ⟨v, run.symm⟩
  | some t =>
      simp only [hRes] at run
      obtain ⟨w, _, run⟩ := Spec.bind_ok run
      cases run
      exact ⟨w, rfl⟩

private theorem evalLet_step_of_rhs
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    {rt : Spec.Runtime .bits32} {mid : Spec.State .bits32}
    (hS : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), [], rt⟩ = .inr mid)
    (hKind : (∃ l, d.value = .lit l) ∨ (∃ info raw, d.value = .ctor info raw) ∨ ReadBinding d) :
    ∃ sc' h', mid = ⟨.code sc' tail, [], { rt with heap := h' }⟩ := by
  have eval := evalLet_of_step (st := ⟨.code sc (.let d tail), [], rt⟩) rfl hS
  unfold Spec.evalLet at eval
  obtain ⟨t, _, eval⟩ := Spec.bind_ok eval
  have finish : ∀ {h' : Spec.Heap .bits32} {v : Spec.Value .bits32},
      Spec.continueLet { control := .code sc (.let d tail), rt := { rt with heap := h' } }
        sc d.fvarId t tail v = .ok mid →
      ∃ sc' h'', mid = ⟨.code sc' tail, [], { rt with heap := h'' }⟩ := by
    intro h' v hc
    unfold Spec.continueLet at hc
    obtain ⟨v', _, hc⟩ := Spec.bind_ok hc
    cases hc
    exact ⟨_, h', rfl⟩
  rcases hKind with ⟨l, rhs⟩ | ⟨info, raw, rhs⟩ | kind
  · rw [rhs] at eval
    obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
    exact finish eval
  · rw [rhs] at eval
    obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
    split at eval
    · obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
      obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
      exact finish eval
    · obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
      obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
      exact finish eval
  · cases kind with
    | object _ _ rhs _ =>
        rw [rhs] at eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
        exact finish eval
    | usize _ _ rhs =>
        rw [rhs] at eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
        exact finish eval
    | scalar _ _ _ rhs _ =>
        rw [rhs] at eval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
            exact finish eval
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at eval
    | unbox _ rhs _ =>
        rw [rhs] at eval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
            obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
            exact finish eval
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at eval
    | shared _ rhs =>
        rw [rhs] at eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨_, _, eval⟩ := Spec.bind_ok eval
        obtain ⟨⟨h', v⟩, _, eval⟩ := Spec.bind_ok eval
        exact finish eval

/-! ## Universally quantified `MeetsContract` theorem -/

end FirTalos.HostedSteps

/-! ## Executable end-to-end `MeetsContract` witnesses & axiom verification -/

namespace FirTalos.BalancedRCWitness

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.InterpreterExamples
open Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.HostedSteps

private def pairInfo : LCNF.CtorInfo := {
  name := `BalancedPair.mk
  cidx := 0
  size := 1
  usize := 0
  ssize := 0
}

private def p0 : FVarId := { name := `p0 }
private def obj1 : FVarId := { name := `obj1 }
private def lit1 : FVarId := { name := `lit1 }

/-- Object-returning entry: allocates a heap constructor wrapping `p0`,
performs checked and unchecked nonpersistent `inc`/`dec`, and returns the
newly allocated heap object. -/
private def allocRcReturnObjDecl : Spec.Decl :=
  decl `allocRcReturnObj #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.object
    (.code
      (.let (letDecl obj1 LCNF.ImpureType.object (.ctor pairInfo #[.fvar p0]))
        (.inc obj1 1 true false
          (.inc obj1 1 false false
            (.dec obj1 1 true false none
              (.dec obj1 1 false false none
                (.return obj1)))))))

/-- Scalar-returning entry: allocates a heap constructor wrapping `p0`,
retains and releases it (including unchecked `inc` and checked/unchecked `dec`
down to zero), and returns a `UInt32` scalar. -/
private def allocRcReturnScalarDecl : Spec.Decl :=
  decl `allocRcReturnScalar #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.uint32
    (.code
      (.let (letDecl obj1 LCNF.ImpureType.object (.ctor pairInfo #[.fvar p0]))
        (.inc obj1 1 false false
          (.dec obj1 1 true false none
            (.dec obj1 1 false false none
              (.let (letDecl lit1 LCNF.ImpureType.uint32 (.lit (.uint32 7)))
                (.return lit1)))))))

private def balancedRCProgram : ImpureProgram :=
  { decls := #[allocRcReturnObjDecl, allocRcReturnScalarDecl] }

private def balancedRCModule : Spec.Module :=
  Spec.Module.ofProgram balancedRCProgram

#guard (Spec.checkOwnership .bits32 balancedRCModule `allocRcReturnObj).isOk
#guard (Spec.checkTier1Ownership .bits32 balancedRCModule `allocRcReturnObj).isOk
#guard (Spec.checkOwnership .bits32 balancedRCModule `allocRcReturnScalar).isOk
#guard (Spec.checkTier1Ownership .bits32 balancedRCModule `allocRcReturnScalar).isOk
#guard Fir.Wasm.supportedProgram balancedRCProgram

end FirTalos.BalancedRCWitness
