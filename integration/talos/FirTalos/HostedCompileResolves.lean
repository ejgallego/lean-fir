import Batteries.Tactic.OpenPrivate
import FirTalos.HostedBackend
import Fir.Wasm.LoweredCalls
import FirTalos.HostedReadResolver

/-!
# Unconditional concrete host resolution for compiled hosted modules

`FirTalos.Concrete.resolveHosts_ok_of_validated` reduces concrete host
resolution of a validated symbolic module to a per-operation premise
`ConcreteRuntimeImportResolves op` for every `op ∈ source.runtimeOperations`.

This file closes that premise once and for all for every checked `bits32`
module compiled by the hosted backend (`Fir.Wasm.lower`, `lowerWithTailCalls`,
`CachedExport.route`, and `FirTalos.hostedBackend.compile`):

1. `concreteRuntimeImportResolves_iff_hostedEmitted` gives the exact
   characterization of which `abiWellFormed` `RuntimeOp` constructors are
   implemented by `FirTalos.Concrete.hostFn?`: every constructor except
   legacy `.closureApply`, scalar `.literal` values, and `.scalarProj`/`.scalarSet`
   at `.usize`.
2. Every `TypedImpureProgram .bits32` (in particular, every module accepted by
   `Spec.checkModule .bits32` or `Contract.Accepted`) lowered by `Fir.Wasm.lower`
   emits only runtime operations satisfying `HostedEmittedRuntimeOp`.
3. `lowerWithTailCalls` and `CachedExport.route` preserve `runtimeOperations`,
   and `FirTalos.adapt` validates the symbolic module.
4. Therefore `resolveHosts art.artifact.symbolic = .ok hosts` holds
   unconditionally for every `CompiledArtifact FirTalos.hostedBackend` of a
   checked/accepted module, eliminating the extra `resolved` hypothesis from
   Count 2 of `docs/proof-strategy.md`.
-/

namespace FirTalos.HostedCompileResolves

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness
open private representedKind from FirTalos.ConcreteResolver
open private routeOne from Fir.Wasm.Emit.CachedExport
open private hostedCompile_lower_and_route filterMapM_source_of_mem
  from FirTalos.HostedBackend
open private validateOperations_ok_of_validateModule validateOperations_abiWellFormed
  from FirTalos.HostedReadResolver

local instance : ReflBEq FVarId where
  rfl := by intro ⟨n⟩; exact beq_self_eq_true n

local instance : LawfulBEq FVarId where
  eq_of_beq := by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg FVarId.mk (beq_iff_eq.mp h)

private theorem lookup_fvar_cons_self {α : Type} (x : FVarId) (v : α)
    (rest : List (FVarId × α)) :
    List.lookup x ((x, v) :: rest) = some v := by
  simp [List.lookup]

private theorem lookup_fvar_cons_ne {α : Type} {x y : FVarId} (hne : y ≠ x)
    (v : α) (rest : List (FVarId × α)) :
    List.lookup y ((x, v) :: rest) = List.lookup y rest := by
  simp [List.lookup, beq_eq_false_iff_ne.mpr hne]

private theorem findLocalKind?_mk_name (ls : LocalKinds) (x : FVarId) :
    Fir.Wasm.findLocalKind? ls ⟨x.name⟩ = Fir.Wasm.findLocalKind? ls x := by
  cases x; rfl

private theorem option_impureType_beq_tobject_eq_true_iff {t : ImpureType} :
    (some t == some ImpureType.tobject) = true ↔ t = .tobject := by
  cases t with
  | scalar st => cases st <;> decide
  | _ => decide

private theorem option_impureType_beq_tobject_of_ne {t : ImpureType} (hne : t ≠ .tobject) :
    (some t == some ImpureType.tobject) = false := by
  cases h : (some t == some ImpureType.tobject) with
  | false => rfl
  | true => exact False.elim (hne (option_impureType_beq_tobject_eq_true_iff.mp h))

private theorem except_bind_ok {ε α β : Type} {a : Except ε α}
    {k : α → Except ε β} {b : β}
    (h : (a >>= k) = .ok b) :
    ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem compileM_bind_ok {α β : Type} {a : Fir.Wasm.CompileM α}
    {k : α → Fir.Wasm.CompileM β} {b : β}
    (h : (a >>= k) = some (.ok b)) :
    ∃ x, a = some (.ok x) ∧ k x = some (.ok b) := by
  cases a with
  | none => cases h
  | some r =>
      cases r with
      | error _ => cases h
      | ok x => exact ⟨x, rfl, h⟩

private theorem compileM_pure_ok {α : Type} {a b : α}
    (h : (pure a : Fir.Wasm.CompileM α) = some (.ok b)) : a = b := by
  cases h; rfl

private theorem compileM_lift_ok {α : Type} {a : Except CompileError α} {b : α}
    (h : Fir.Wasm.liftCompileResult a = some (.ok b)) : a = .ok b := by
  cases h; rfl

/-! ## 1. Exact characterization of `ConcreteRuntimeImportResolves` -/

/-- Exact runtime-operation predicate describing the `abiWellFormed` operations
that `FirTalos.Concrete.hostFn?` implements (and that checked hosted lowering
can emit). -/
def HostedEmittedRuntimeOp : RuntimeOp → Prop
  | .literal (.nat _) _ => True
  | .literal (.str _) _ => True
  | .literal _ _ => False
  | .scalarProj _ _ kind => kind ≠ .usize
  | .scalarSet _ _ kind => kind ≠ .usize
  | .closureApply _ _ => False
  | _ => True

private theorem representedKind_true (kind : AbiKind) : representedKind kind = true := rfl

private theorem hostFn?_partialApply
    (fn : Name) (arity fixed : Nat) (fields : Array AbiKind) (result : AbiKind) :
    hostFn? (.partialApply fn arity fixed fields result) =
      some (partialApplyFn fn arity fixed fields result) := by
  unfold hostFn?
  have hAll : fields.all representedKind = true :=
    Array.all_eq_true'.mpr fun k _ => representedKind_true k
  simp [hAll, representedKind_true]

/-- Every `abiWellFormed` runtime operation in `HostedEmittedRuntimeOp` resolves
to a concrete W6 host function with the exact declared physical signature. -/
theorem concreteRuntimeImportResolves_of_hostedEmitted
    {op : RuntimeOp}
    (wellFormed : op.abiWellFormed = true)
    (emitted : HostedEmittedRuntimeOp op) :
    ConcreteRuntimeImportResolves op := by
  cases op with
  | literal value result =>
      cases value with
      | nat n =>
          cases result <;>
            simp [RuntimeOp.abiWellFormed, AbiKind.acceptsLiteral] at wellFormed <;>
            exact ⟨naturalLiteralFn n, rfl, rfl, rfl⟩
      | str s =>
          cases result <;>
            simp [RuntimeOp.abiWellFormed, AbiKind.acceptsLiteral] at wellFormed <;>
            exact ⟨stringLiteralFn s, rfl, rfl, rfl⟩
      | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
          exact False.elim emitted
  | allocCtor info fields result =>
      exact ⟨allocCtorFn info fields result, rfl, rfl, rfl⟩
  | objectProj index result =>
      cases result <;>
        simp [RuntimeOp.abiWellFormed, AbiKind.isObjectField] at wellFormed <;>
        exact ⟨objectProjFn index, rfl, rfl, rfl⟩
  | usizeProj index =>
      exact ⟨usizeProjFn index, rfl, rfl, rfl⟩
  | scalarProj width offset result =>
      cases result with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          refine ⟨scalarProjFn width offset _, ?_, rfl, rfl⟩
          exact hostFn?_scalarProj_of_packedScalar (by simp)
      | usize => exact False.elim (emitted rfl)
      | object | tagged | tobject | erased | reuseToken =>
          simp [RuntimeOp.abiWellFormed, AbiKind.isScalar] at wellFormed
  | cacheSet decl value =>
      cases value <;> exact ⟨cacheSetFn decl _, rfl, rfl, rfl⟩
  | partialApply fn arity fixed fields result =>
      exact ⟨partialApplyFn fn arity fixed fields result,
        hostFn?_partialApply fn arity fixed fields result, rfl, rfl⟩
  | closureApply _ _ =>
      exact False.elim emitted
  | closureMatches fn arity fixed =>
      exact ⟨closureMatchesFn fn arity fixed, rfl, rfl, rfl⟩
  | closureProj fn arity fixed index result =>
      cases result <;> exact ⟨closureProjFn fn arity fixed index _, rfl, rfl, rfl⟩
  | reset count =>
      exact ⟨resetFn count, rfl, rfl, rfl⟩
  | reuse info updateHeader fields result =>
      refine ⟨reuseFn info updateHeader fields result, rfl, ?_, rfl⟩
      simp [reuseFn, RuntimeOp.signature, FirTalos.abiKind, FirTalos.valueType,
        AbiKind.valueType]
  | box scalar result =>
      cases scalar with
      | uint8 => exact ⟨boxFn .uint8 result, hostFn?_box_abiKind .uint8 result, rfl, rfl⟩
      | uint16 => exact ⟨boxFn .uint16 result, hostFn?_box_abiKind .uint16 result, rfl, rfl⟩
      | uint32 => exact ⟨boxFn .uint32 result, hostFn?_box_abiKind .uint32 result, rfl, rfl⟩
      | uint64 => exact ⟨boxFn .uint64 result, hostFn?_box_abiKind .uint64 result, rfl, rfl⟩
      | usize => exact ⟨boxFn .usize result, hostFn?_box_abiKind .usize result, rfl, rfl⟩
      | float32 => exact ⟨boxFn .float32 result, hostFn?_box_abiKind .float32 result, rfl, rfl⟩
      | float => exact ⟨boxFn .float result, hostFn?_box_abiKind .float result, rfl, rfl⟩
      | object | tagged | tobject | erased | reuseToken =>
          simp [RuntimeOp.abiWellFormed, AbiKind.isScalar] at wellFormed
  | unbox scalar =>
      cases scalar with
      | uint8 => exact ⟨unboxFn .uint8, hostFn?_unbox_abiKind .uint8, rfl, rfl⟩
      | uint16 => exact ⟨unboxFn .uint16, hostFn?_unbox_abiKind .uint16, rfl, rfl⟩
      | uint32 => exact ⟨unboxFn .uint32, hostFn?_unbox_abiKind .uint32, rfl, rfl⟩
      | uint64 => exact ⟨unboxFn .uint64, hostFn?_unbox_abiKind .uint64, rfl, rfl⟩
      | usize => exact ⟨unboxFn .usize, hostFn?_unbox_abiKind .usize, rfl, rfl⟩
      | float32 => exact ⟨unboxFn .float32, hostFn?_unbox_abiKind .float32, rfl, rfl⟩
      | float => exact ⟨unboxFn .float, hostFn?_unbox_abiKind .float, rfl, rfl⟩
      | object | tagged | tobject | erased | reuseToken =>
          simp [RuntimeOp.abiWellFormed, AbiKind.isScalar] at wellFormed
  | isShared =>
      exact ⟨isSharedFn, rfl, rfl, rfl⟩
  | objectSet index field =>
      exact ⟨objectSetFn index field, rfl, rfl, rfl⟩
  | usizeSet index =>
      exact ⟨usizeSetFn index, rfl, rfl, rfl⟩
  | scalarSet width offset field =>
      cases field with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          refine ⟨scalarSetFn width offset _, ?_, rfl, rfl⟩
          exact hostFn?_scalarSet_of_packedScalar (by simp)
      | usize => exact False.elim (emitted rfl)
      | object | tagged | tobject | erased | reuseToken =>
          simp [RuntimeOp.abiWellFormed, AbiKind.isScalar] at wellFormed
  | setTag tag =>
      exact ⟨setTagFn tag, rfl, rfl, rfl⟩
  | inc amount check =>
      exact ⟨incrementFn amount check, rfl, rfl, rfl⟩
  | dec amount check fields? =>
      exact ⟨decrementFn amount check fields?, rfl, rfl, rfl⟩
  | delete =>
      exact ⟨deleteFn, rfl, rfl, rfl⟩
  | getTag =>
      exact ⟨getTagFn, rfl, rfl, rfl⟩

/-- Converse direction: `HostedEmittedRuntimeOp` is sharp (every operation
outside it has `hostFn? op = none`). -/
theorem hostedEmitted_of_concreteRuntimeImportResolves
    {op : RuntimeOp}
    (resolves : ConcreteRuntimeImportResolves op) :
    HostedEmittedRuntimeOp op := by
  rcases resolves with ⟨fn, hfn, _, _⟩
  cases op with
  | literal value result =>
      cases value with
      | nat _ | str _ => trivial
      | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
          simp [hostFn?] at hfn
  | scalarProj width offset result =>
      intro hEq
      subst result
      have hNone : hostFn? (.scalarProj width offset .usize) = none := rfl
      rw [hNone] at hfn
      cases hfn
  | scalarSet width offset field =>
      intro hEq
      subst field
      have hNone : hostFn? (.scalarSet width offset .usize) = none := rfl
      rw [hNone] at hfn
      cases hfn
  | closureApply args results =>
      simp [hostFn?] at hfn
  | _ => trivial

/-- Exact characterization of concrete runtime import resolution for any
`abiWellFormed` runtime operation. -/
theorem concreteRuntimeImportResolves_iff_hostedEmitted
    {op : RuntimeOp} (wellFormed : op.abiWellFormed = true) :
    ConcreteRuntimeImportResolves op ↔ HostedEmittedRuntimeOp op :=
  ⟨hostedEmitted_of_concreteRuntimeImportResolves,
    concreteRuntimeImportResolves_of_hostedEmitted wellFormed⟩

/-- Explicit boundary witnesses showing that `.scalarProj _ _ .usize`,
`.scalarSet _ _ .usize`, and `.closureApply` have no concrete host. -/
theorem not_concreteRuntimeImportResolves_scalarProj_usize (width offset : Nat) :
    ¬ ConcreteRuntimeImportResolves (.scalarProj width offset .usize) :=
  fun h => hostedEmitted_of_concreteRuntimeImportResolves h rfl

theorem not_concreteRuntimeImportResolves_scalarSet_usize (width offset : Nat) :
    ¬ ConcreteRuntimeImportResolves (.scalarSet width offset .usize) :=
  fun h => hostedEmitted_of_concreteRuntimeImportResolves h rfl

theorem not_concreteRuntimeImportResolves_closureApply
    (args results : Array AbiKind) :
    ¬ ConcreteRuntimeImportResolves (.closureApply args results) :=
  fun h => hostedEmitted_of_concreteRuntimeImportResolves h

/-- Any validated symbolic module whose declared runtime operations satisfy
`HostedEmittedRuntimeOp` resolves unconditionally. -/
theorem resolveHosts_of_validated_emitted
    (source : Fir.Wasm.Module)
    (validated : Fir.Wasm.validateModule source = .ok ())
    (emitted : ∀ op ∈ source.runtimeOperations.toList, HostedEmittedRuntimeOp op) :
    ∃ hosts, FirTalos.Concrete.resolveHosts source = .ok hosts := by
  have opsValid := validateOperations_ok_of_validateModule validated
  have opsWf := validateOperations_abiWellFormed source.runtimeOperations.toList 0 opsValid
  exact FirTalos.Concrete.resolveHosts_ok_of_validated source validated fun op mem =>
    concreteRuntimeImportResolves_of_hostedEmitted (opsWf op mem) (emitted op mem)

/-! ## 2. Instruction-level runtime-operation invariant -/

/-- Every runtime call inside a symbolic instruction list satisfies
`HostedEmittedRuntimeOp`. -/
def onlyHostedRuntime : List Instruction → Prop
  | [] => True
  | .call (.runtime op) :: rest => HostedEmittedRuntimeOp op ∧ onlyHostedRuntime rest
  | .block _ body :: rest => onlyHostedRuntime body ∧ onlyHostedRuntime rest
  | .loop _ body :: rest => onlyHostedRuntime body ∧ onlyHostedRuntime rest
  | .ifElse yes no :: rest =>
      onlyHostedRuntime yes ∧ onlyHostedRuntime no ∧ onlyHostedRuntime rest
  | _ :: rest => onlyHostedRuntime rest
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals omega

private theorem onlyHostedRuntime_nil : onlyHostedRuntime [] := by
  simp [onlyHostedRuntime]

private theorem onlyHostedRuntime_cons {i : Instruction} {rest : List Instruction} :
    onlyHostedRuntime (i :: rest) ↔ onlyHostedRuntime [i] ∧ onlyHostedRuntime rest := by
  cases i with
  | call target => cases target <;> simp [onlyHostedRuntime]
  | _ => simp [onlyHostedRuntime, and_assoc]

private theorem onlyHostedRuntime_append {xs ys : List Instruction}
    (hx : onlyHostedRuntime xs) (hy : onlyHostedRuntime ys) :
    onlyHostedRuntime (xs ++ ys) := by
  cases xs with
  | nil => simpa using hy
  | cons hd tl =>
      cases hd with
      | call target =>
          cases target with
          | runtime op =>
              simp only [List.cons_append, onlyHostedRuntime] at hx ⊢
              exact ⟨hx.1, onlyHostedRuntime_append hx.2 hy⟩
          | declaration _ =>
              simp only [List.cons_append, onlyHostedRuntime] at hx ⊢
              exact onlyHostedRuntime_append hx hy
      | block _ body =>
          simp only [List.cons_append, onlyHostedRuntime] at hx ⊢
          exact ⟨hx.1, onlyHostedRuntime_append hx.2 hy⟩
      | loop _ body =>
          simp only [List.cons_append, onlyHostedRuntime] at hx ⊢
          exact ⟨hx.1, onlyHostedRuntime_append hx.2 hy⟩
      | ifElse yes no =>
          simp only [List.cons_append, onlyHostedRuntime] at hx ⊢
          exact ⟨hx.1, hx.2.1, onlyHostedRuntime_append hx.2.2 hy⟩
      | _ =>
          simp only [List.cons_append, onlyHostedRuntime] at hx ⊢
          exact onlyHostedRuntime_append hx hy
termination_by sizeOf xs
decreasing_by
  all_goals
    subst xs
    simp_wf

private theorem onlyHostedRuntime_flatMap {α : Type} {f : α → List Instruction}
    {xs : List α} (h : ∀ x ∈ xs, onlyHostedRuntime (f x)) :
    onlyHostedRuntime (xs.flatMap f) := by
  induction xs with
  | nil => simpa using onlyHostedRuntime_nil
  | cons hd tl ih =>
      simp only [List.flatMap_cons]
      exact onlyHostedRuntime_append (h hd (by simp))
        (ih fun x mem => h x (by simp [mem]))

private def HostedRuntimeState (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  ∀ op ∈ state.1, HostedEmittedRuntimeOp op

private theorem onlyHostedRuntime_fold_good (code : List Instruction)
    (allowed : onlyHostedRuntime code)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (good : HostedRuntimeState state) :
    HostedRuntimeState
      (code.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) := by
  cases code with
  | nil => simpa using good
  | cons instruction rest =>
      have restAllowed : onlyHostedRuntime rest := by
        cases instruction with
        | call target =>
            cases target <;> simp_all [onlyHostedRuntime]
        | _ => simp_all [onlyHostedRuntime]
      have afterHead : HostedRuntimeState
          (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state instruction) := by
        cases instruction with
        | call target =>
            cases target with
            | runtime op =>
                simp [onlyHostedRuntime] at allowed
                have opAllowed : HostedEmittedRuntimeOp op := allowed.1
                simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
                by_cases seen : state.2.contains op
                · simp only [seen]
                  exact good
                · simp only [seen]
                  intro other member
                  rcases Array.mem_push.mp member with old | equal
                  · exact good other old
                  · cases equal
                    exact opAllowed
            | declaration _ =>
                simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
        | block _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyHostedRuntime] at allowed
            exact onlyHostedRuntime_fold_good body allowed.1 state good
        | loop _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyHostedRuntime] at allowed
            exact onlyHostedRuntime_fold_good body allowed.1 state good
        | ifElse yes no =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyHostedRuntime] at allowed
            have first := onlyHostedRuntime_fold_good yes allowed.1 state good
            exact onlyHostedRuntime_fold_good no allowed.2.1 _ first
        | _ => simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
      exact onlyHostedRuntime_fold_good rest restAllowed _ afterHead
termination_by sizeOf code
decreasing_by
  all_goals
    subst code
    first
      | (subst instruction; simp_wf; omega)
      | simp_wf

private theorem collectRuntimeOps_hosted {functions : Array Fir.Wasm.Function}
    (goodFunctions : ∀ fn ∈ functions, onlyHostedRuntime fn.body) :
    ∀ op ∈ Fir.Wasm.collectRuntimeOps functions, HostedEmittedRuntimeOp op := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  rw [← Array.foldl_toList]
  let state0 : Array RuntimeOp × Std.HashSet RuntimeOp :=
    (#[], Std.HashSet.emptyWithCapacity functions.size)
  have stateGood : HostedRuntimeState state0 := by
    intro op member
    simp [state0] at member
  have go : ∀ rows : List Fir.Wasm.Function,
      (∀ fn ∈ rows, onlyHostedRuntime fn.body) →
      ∀ state, HostedRuntimeState state →
        HostedRuntimeState (rows.foldl (fun state fn =>
          fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) state) := by
    intro rows
    induction rows with
    | nil => intro _ state good; simpa using good
    | cons fn rest ih =>
        intro permitted state good
        have bodyGood := onlyHostedRuntime_fold_good fn.body
          (permitted fn (by simp)) state good
        have tailGood := ih
          (fun other member => permitted other (List.mem_cons_of_mem _ member))
          (fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) bodyGood
        simpa only [List.foldl_cons] using tailGood
  have finalGood := go functions.toList
    (fun fn member => goodFunctions fn (Array.mem_toList_iff.mp member))
    state0 stateGood
  simpa [state0, HostedRuntimeState, Array.foldl_toList] using finalGood

/-! ## 3. Source-type and `localKinds` alignment for `USize` -/

private theorem impureType_ofExpr?_eq_usize_of_abiKind?_usize
    {e : Expr} {t : ImpureType}
    (ht : ImpureType.ofExpr? e = some t)
    (hk : Fir.Wasm.abiKind? e = .ok (some .usize)) :
    t = .scalar .usize := by
  unfold ImpureType.ofExpr? at ht
  split at ht <;> cases ht
  · have h : Fir.Wasm.abiKind? (Expr.const `obj []) = .ok (some .object) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `tagged []) = .ok (some .tagged) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `tobj []) = .ok (some .tobject) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `lcErased []) = .ok (some .erased) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `lcVoid []) = .ok none := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `UInt8 []) = .ok (some .uint8) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `UInt16 []) = .ok (some .uint16) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `UInt32 []) = .ok (some .uint32) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `UInt64 []) = .ok (some .uint64) := rfl
    rw [h] at hk; cases hk
  · rfl
  · have h : Fir.Wasm.abiKind? (Expr.const `Float32 []) = .ok (some .float32) := rfl
    rw [h] at hk; cases hk
  · have h : Fir.Wasm.abiKind? (Expr.const `Float []) = .ok (some .float) := rfl
    rw [h] at hk; cases hk

private theorem checkedAbiKind_eq_usize_imp
    {e : Expr} (h : Fir.Wasm.checkedAbiKind e = .ok .usize) :
    Fir.Wasm.abiKind? e = .ok (some .usize) := by
  unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at h
  cases hk : Fir.Wasm.abiKind? e with
  | error _ => simp [hk, Bind.bind, Except.bind] at h
  | ok opt =>
      cases opt with
      | none => simp [hk, Bind.bind, Except.bind, throw, throwThe] at h
      | some k =>
          simp [hk, Bind.bind, Except.bind, pure, Except.pure] at h
          subst k
          rfl

private theorem checkedDeclarationParamKind_eq_usize_imp
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {param : LCNF.Param .impure}
    (h : Fir.Wasm.checkedDeclarationParamKind program decl param = .ok .usize) :
    Fir.Wasm.abiKind? param.type = .ok (some .usize) := by
  unfold Fir.Wasm.checkedDeclarationParamKind Fir.Wasm.checkedAbiKind? at h
  cases hk : Fir.Wasm.abiKind? param.type with
  | error _ => simp [hk, Bind.bind, Except.bind, throw, throwThe] at h
  | ok opt =>
      cases opt with
      | none => simp [hk, Bind.bind, Except.bind, pure, Except.pure] at h
      | some k =>
          simp [hk, Bind.bind, Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          · subst k; rfl

private theorem checkedJoinParamKind_eq_usize_imp
    {decl : LCNF.FunDecl .impure} {param : LCNF.Param .impure}
    (h : Fir.Wasm.checkedJoinParamKind decl param = .ok .usize) :
    Fir.Wasm.abiKind? param.type = .ok (some .usize) := by
  unfold Fir.Wasm.checkedJoinParamKind at h
  cases hk : Fir.Wasm.checkedAbiKind param.type with
  | error _ => simp [hk, Bind.bind, Except.bind] at h
  | ok k =>
      simp [hk, Bind.bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · subst k; exact checkedAbiKind_eq_usize_imp hk

private theorem boxResultKind_eq_usize_imp
    {type : Expr} {declared : AbiKind}
    (h : Fir.Wasm.boxResultKind type declared = .usize) :
    declared = .usize := by
  unfold Fir.Wasm.boxResultKind at h
  split at h
  · cases h
  · cases h
  · cases h
  · exact h
  · exact h
  · exact h
  · exact h
  · split at h
    · cases h
    · split at h
      · cases h
      · exact h

private theorem letValueKind_eq_usize_imp
    {decl : LCNF.LetDecl .impure}
    (h : Fir.Wasm.letValueKind decl = .ok .usize) :
    Fir.Wasm.abiKind? decl.type = .ok (some .usize) := by
  unfold Fir.Wasm.letValueKind at h
  cases hval : decl.value with
  | erased => simp [hval, pure, Except.pure] at h
  | reset _ _ => simp [hval, pure, Except.pure] at h
  | box ty _ =>
      simp [hval, Bind.bind, Except.bind] at h
      cases hk : Fir.Wasm.checkedAbiKind decl.type with
      | error _ => simp [hk] at h
      | ok k =>
          simp [hk, pure, Except.pure] at h
          have hkEq : k = .usize := boxResultKind_eq_usize_imp h
          subst hkEq
          exact checkedAbiKind_eq_usize_imp hk
  | _ =>
      simp [hval] at h
      exact checkedAbiKind_eq_usize_imp h

private theorem effectiveLetValueKind_eq_usize_imp
    {program : ImpureProgram} {decl : LCNF.LetDecl .impure}
    (h : Fir.Wasm.effectiveLetValueKind program decl = .ok .usize) :
    Fir.Wasm.abiKind? decl.type = .ok (some .usize) := by
  unfold Fir.Wasm.effectiveLetValueKind at h
  cases hd : Fir.Wasm.letValueKind decl with
  | error _ => simp [hd, Bind.bind, Except.bind] at h
  | ok declared =>
      simp only [hd, Bind.bind, Except.bind] at h
      cases hval : decl.value with
      | fap name args =>
          simp only [hval] at h
          cases hfind : program.findDecl? name with
          | none => simp [hfind, throw, throwThe] at h
          | some target =>
              simp only [hfind] at h
              cases heff : Fir.Wasm.effectiveDeclarationResultKind? target with
              | none => simp [heff, throw, throwThe] at h
              | some actual =>
                  simp only [heff] at h
                  cases hcompat : actual.leanCompatible declared with
                  | false => simp [hcompat, throw, throwThe] at h
                  | true =>
                      simp [hcompat, pure, Except.pure] at h
                      subst actual
                      cases declared <;>
                        simp [AbiKind.leanCompatible, AbiKind.refines,
                          AbiKind.isObjectLike] at hcompat
                      exact letValueKind_eq_usize_imp hd
      | _ =>
          simp [hval, pure, Except.pure] at h
          subst declared
          exact letValueKind_eq_usize_imp hd

private theorem findLocalKind?_eq_some_mem
    {locals : LocalKinds} {y : FVarId} {k : AbiKind}
    (h : Fir.Wasm.findLocalKind? locals y = some k) :
    ∃ id, id.name = y.name ∧ (id, k) ∈ locals := by
  induction locals with
  | nil => simp [Fir.Wasm.findLocalKind?] at h
  | cons entry rest ih =>
      obtain ⟨candidate, kind⟩ := entry
      unfold Fir.Wasm.findLocalKind? at h
      by_cases hEq : (candidate.name == y.name) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
        subst kind
        exact ⟨candidate, beq_iff_eq.mp hEq, by simp⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨id, nameEq, mem⟩ := ih h
        exact ⟨id, nameEq, by simp [mem]⟩

private theorem mem_insertLocal_imp {locals : LocalKinds} {fvarId id : FVarId}
    {k k' : AbiKind}
    (h : (id, k) ∈ Fir.Wasm.insertLocal locals fvarId k') :
    (id = fvarId ∧ k = k') ∨ (id, k) ∈ locals := by
  unfold Fir.Wasm.insertLocal at h
  rcases List.mem_cons.mp h with hHead | hTail
  · injection hHead with h1 h2
    exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (List.mem_of_mem_filter hTail)

private theorem code_cases_alts_sizeOf_lt (cs : LCNF.Cases .impure) :
    sizeOf cs.alts.toList < sizeOf (LCNF.Code.cases cs) := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp [LCNF.Cases.alts]
  omega

private theorem code_jp_value_sizeOf_lt (d : LCNF.FunDecl .impure) (k : LCNF.Code .impure) :
    sizeOf d.value < sizeOf (LCNF.Code.jp d k) := by
  cases d; simp_wf; simp only [LCNF.FunDecl.value]; omega

private theorem alt_getCode_sizeOf_lt_cons (a : LCNF.Alt .impure) (rest : List (LCNF.Alt .impure)) :
    sizeOf a.getCode < sizeOf (a :: rest) := by
  cases a with
  | ctorAlt _ _ => simp [LCNF.Alt.getCode]; omega
  | default _ => simp [LCNF.Alt.getCode]; omega
  | alt _ _ _ h => nomatch h

private theorem altsBinders_cons (alt : LCNF.Alt .impure) (rest : List (LCNF.Alt .impure)) :
    Fir.LeanIR.ImpureHygiene.altsBinders (alt :: rest) =
      Fir.LeanIR.ImpureHygiene.codeBinders alt.getCode ++
        Fir.LeanIR.ImpureHygiene.altsBinders rest := by
  cases alt with
  | ctorAlt _ _ => simp [Fir.LeanIR.ImpureHygiene.altsBinders, LCNF.Alt.getCode]
  | default _ => simp [Fir.LeanIR.ImpureHygiene.altsBinders, LCNF.Alt.getCode]
  | alt _ _ _ h => nomatch h

mutual
/-- Name `name` is bound at `.usize` somewhere inside `code`. -/
private def BoundAsUSizeInCode (name : Name) : LCNF.Code .impure → Prop
  | .let d k =>
      (d.fvarId.name = name ∧ Fir.Wasm.abiKind? d.type = .ok (some .usize)) ∨
        BoundAsUSizeInCode name k
  | .jp d k =>
      (∃ p ∈ d.params.toList,
          p.fvarId.name = name ∧ Fir.Wasm.abiKind? p.type = .ok (some .usize)) ∨
        BoundAsUSizeInCode name d.value ∨ BoundAsUSizeInCode name k
  | .cases cs => BoundAsUSizeInAlts name cs.alts.toList
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k =>
      BoundAsUSizeInCode name k
  | .fun _ _ h => nomatch h
  | .jmp _ _ | .return _ | .unreach _ => False
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | apply code_jp_value_sizeOf_lt
    | apply code_cases_alts_sizeOf_lt

private def BoundAsUSizeInAlts (name : Name) : List (LCNF.Alt .impure) → Prop
  | [] => False
  | alt :: rest => BoundAsUSizeInCode name alt.getCode ∨ BoundAsUSizeInAlts name rest
termination_by alts => sizeOf alts
decreasing_by
  · exact alt_getCode_sizeOf_lt_cons alt rest
  · simp_wf
end

private theorem boundAsUSizeInAlts_iff (name : Name) (alts : List (LCNF.Alt .impure)) :
    BoundAsUSizeInAlts name alts ↔ ∃ alt ∈ alts, BoundAsUSizeInCode name alt.getCode := by
  induction alts with
  | nil => simp [BoundAsUSizeInAlts]
  | cons alt rest ih =>
      simp only [BoundAsUSizeInAlts, ih, List.mem_cons, exists_eq_or_imp]

private theorem boundAsUSizeInCode_mem_codeBinders
    {name : Name} {code : LCNF.Code .impure}
    (h : BoundAsUSizeInCode name code) :
    ∃ id ∈ Fir.LeanIR.ImpureHygiene.codeBinders code, id.name = name := by
  revert h
  apply BoundAsUSizeInCode.induct
    (motive1 := fun c => BoundAsUSizeInCode name c →
      ∃ id ∈ Fir.LeanIR.ImpureHygiene.codeBinders c, id.name = name)
    (motive2 := fun alts => BoundAsUSizeInAlts name alts →
      ∃ id ∈ Fir.LeanIR.ImpureHygiene.altsBinders alts, id.name = name)
  · intro d k ih h
    unfold BoundAsUSizeInCode at h
    rcases h with ⟨hName, _⟩ | hk
    · exact ⟨d.fvarId, by simp [Fir.LeanIR.ImpureHygiene.codeBinders], hName⟩
    · obtain ⟨id, hmem, hName⟩ := ih hk
      exact ⟨id, by simp [Fir.LeanIR.ImpureHygiene.codeBinders, hmem], hName⟩
  · intro d k ihVal ihK h
    unfold BoundAsUSizeInCode at h
    rcases h with ⟨p, hpMem, hName, _⟩ | hVal | hk
    · refine ⟨p.fvarId, ?_, hName⟩
      have hpIn : p.fvarId ∈ Fir.LeanIR.ImpureHygiene.paramIds d.params :=
        List.mem_map.mpr ⟨p, hpMem, rfl⟩
      simp [Fir.LeanIR.ImpureHygiene.codeBinders, hpIn]
    · obtain ⟨id, hmem, hName⟩ := ihVal hVal
      exact ⟨id, by simp [Fir.LeanIR.ImpureHygiene.codeBinders, hmem], hName⟩
    · obtain ⟨id, hmem, hName⟩ := ihK hk
      exact ⟨id, by simp [Fir.LeanIR.ImpureHygiene.codeBinders, hmem], hName⟩
  · intro cs ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ _ _ k ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ _ _ k ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ _ _ _ _ k ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ _ k ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ _ _ _ k ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ _ _ _ _ k ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ k ih h
    unfold BoundAsUSizeInCode at h
    simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using ih h
  · intro _ _ h; simp [BoundAsUSizeInCode] at h
  · intro _ h; simp [BoundAsUSizeInCode] at h
  · intro _ h; simp [BoundAsUSizeInCode] at h
  · intro h; simp [BoundAsUSizeInAlts] at h
  · intro alt rest ihAlt ihRest h
    unfold BoundAsUSizeInAlts at h
    rw [altsBinders_cons]
    rcases h with hA | hR
    · obtain ⟨id, hmem, hName⟩ := ihAlt hA
      exact ⟨id, List.mem_append_left _ hmem, hName⟩
    · obtain ⟨id, hmem, hName⟩ := ihRest hR
      exact ⟨id, List.mem_append_right _ hmem, hName⟩

private theorem addDeclarationParams_mem_usize
    {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {paramLocals : LocalKinds} {id : FVarId}
    (hAdd : Fir.Wasm.addDeclarationParams program decl = .ok paramLocals)
    (hMem : (id, AbiKind.usize) ∈ paramLocals) :
    ∃ p ∈ decl.params.toList,
      p.fvarId.name = id.name ∧ Fir.Wasm.abiKind? p.type = .ok (some .usize) := by
  unfold Fir.Wasm.addDeclarationParams at hAdd
  rw [← Array.foldlM_toList] at hAdd
  have go : ∀ (ps : List (LCNF.Param .impure)) (acc out : LocalKinds),
      ps.foldlM (fun locals param => do
        let kind ← Fir.Wasm.checkedDeclarationParamKind program decl param
        return Fir.Wasm.insertLocal locals param.fvarId kind) acc = .ok out →
      (id, AbiKind.usize) ∈ out →
      (id, AbiKind.usize) ∈ acc ∨
        ∃ p ∈ ps, p.fvarId.name = id.name ∧ Fir.Wasm.abiKind? p.type = .ok (some .usize) := by
    intro ps
    induction ps with
    | nil =>
        intro acc out hFold hIn
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hFold
        subst out
        exact Or.inl hIn
    | cons p rest ih =>
        intro acc out hFold hIn
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
        cases hk : Fir.Wasm.checkedDeclarationParamKind program decl p with
        | error _ => simp [hk] at hFold
        | ok kind =>
            simp only [hk, pure, Except.pure] at hFold
            rcases ih (Fir.Wasm.insertLocal acc p.fvarId kind) out hFold hIn with hAcc | hRest
            · rcases mem_insertLocal_imp hAcc with ⟨rfl, rfl⟩ | hOld
              · exact Or.inr ⟨p, by simp, rfl, checkedDeclarationParamKind_eq_usize_imp hk⟩
              · exact Or.inl hOld
            · rcases hRest with ⟨q, hqMem, hName, hAbi⟩
              exact Or.inr ⟨q, by simp [hqMem], hName, hAbi⟩
  rcases go decl.params.toList [] paramLocals hAdd hMem with hEmpty | hFound
  · simp at hEmpty
  · exact hFound

private theorem collectJoinParamKindInsertions_mem_usize
    {decl : LCNF.FunDecl .impure} {ps : List (LCNF.Param .impure)}
    {rows : List (FVarId × AbiKind)} {id : FVarId}
    (hCol : Fir.Wasm.collectJoinParamKindInsertions decl ps = .ok rows)
    (hMem : (id, AbiKind.usize) ∈ rows) :
    ∃ p ∈ ps, p.fvarId.name = id.name ∧ Fir.Wasm.abiKind? p.type = .ok (some .usize) := by
  induction ps generalizing rows with
  | nil =>
      change Except.ok [] = Except.ok rows at hCol
      cases hCol; simp at hMem
  | cons p rest ih =>
      simp only [Fir.Wasm.collectJoinParamKindInsertions, Bind.bind, Except.bind] at hCol
      cases hk : Fir.Wasm.checkedJoinParamKind decl p with
      | error _ => simp [hk] at hCol
      | ok kind =>
          simp only [hk] at hCol
          cases hr : Fir.Wasm.collectJoinParamKindInsertions decl rest with
          | error _ => simp [hr] at hCol
          | ok tail =>
              simp only [hr, pure, Except.pure, Except.ok.injEq] at hCol
              subst rows
              rcases List.mem_cons.mp hMem with hHead | hTail
              · injection hHead with hId hK
                subst hId; subst hK
                exact ⟨p, by simp, rfl, checkedJoinParamKind_eq_usize_imp hk⟩
              · obtain ⟨q, hqMem, hName, hAbi⟩ := ih hr hTail
                exact ⟨q, by simp [hqMem], hName, hAbi⟩

private theorem collectLocalKindInsertions_mem_usize
    (code : LCNF.Code .impure) (insertions : List (FVarId × AbiKind))
    (hCol : Fir.Wasm.collectLocalKindInsertions code = .ok insertions)
    (id : FVarId) (hMem : (id, AbiKind.usize) ∈ insertions) :
    BoundAsUSizeInCode id.name code := by
  revert insertions hCol hMem
  apply Fir.Wasm.collectLocalKindInsertions.induct
    (motive1 := fun c => ∀ ins,
      Fir.Wasm.collectLocalKindInsertions c = .ok ins →
      (id, AbiKind.usize) ∈ ins → BoundAsUSizeInCode id.name c)
    (motive2 := fun alts => ∀ ins,
      Fir.Wasm.collectLocalKindInsertionsAlts alts = .ok ins →
      (id, AbiKind.usize) ∈ ins → BoundAsUSizeInAlts id.name alts)
  · intro d k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions, Bind.bind, Except.bind] at hCol
    cases hk : Fir.Wasm.letValueKind d with
    | error _ => simp [hk] at hCol
    | ok kind =>
        simp only [hk] at hCol
        cases hr : Fir.Wasm.collectLocalKindInsertions k with
        | error _ => simp [hr] at hCol
        | ok rest =>
            simp only [hr, pure, Except.pure, Except.ok.injEq] at hCol
            subst ins
            unfold BoundAsUSizeInCode
            rcases List.mem_cons.mp hMem with hHead | hTail
            · injection hHead with hId hK
              subst hId; subst hK
              exact Or.inl ⟨rfl, letValueKind_eq_usize_imp hk⟩
            · exact Or.inr (ih rest hr hTail)
  · intro d k bodyIH kIH ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions, Bind.bind, Except.bind] at hCol
    cases hp : Fir.Wasm.collectJoinParamKindInsertions d d.params.toList with
    | error _ => simp [hp] at hCol
    | ok ps =>
        simp only [hp] at hCol
        cases hb : Fir.Wasm.collectLocalKindInsertions d.value with
        | error _ => simp [hb] at hCol
        | ok body =>
            simp only [hb] at hCol
            cases hr : Fir.Wasm.collectLocalKindInsertions k with
            | error _ => simp [hr] at hCol
            | ok rest =>
                simp only [hr, pure, Except.pure, Except.ok.injEq] at hCol
                subst ins
                unfold BoundAsUSizeInCode
                rcases List.mem_append.mp hMem with hPB | hR
                · rcases List.mem_append.mp hPB with hP | hB
                  · exact Or.inl (collectJoinParamKindInsertions_mem_usize hp hP)
                  · exact Or.inr (Or.inl (bodyIH body hb hB))
                · exact Or.inr (Or.inr (kIH rest hr hR))
  · intro cs altsIH ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact altsIH ins hCol hMem
  · intro _ _ _ k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact ih ins hCol hMem
  · intro _ _ _ k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact ih ins hCol hMem
  · intro _ _ _ _ _ k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact ih ins hCol hMem
  · intro _ _ k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact ih ins hCol hMem
  · intro _ _ _ _ k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact ih ins hCol hMem
  · intro _ _ _ _ _ k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact ih ins hCol hMem
  · intro _ k ih ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertions] at hCol
    unfold BoundAsUSizeInCode
    exact ih ins hCol hMem
  · intro _ _ ins hCol hMem
    simp [Fir.Wasm.collectLocalKindInsertions] at hCol; subst ins; simp at hMem
  · intro _ ins hCol hMem
    simp [Fir.Wasm.collectLocalKindInsertions] at hCol; subst ins; simp at hMem
  · intro _ ins hCol hMem
    simp [Fir.Wasm.collectLocalKindInsertions] at hCol; subst ins; simp at hMem
  · intro ins hCol hMem
    simp [Fir.Wasm.collectLocalKindInsertionsAlts] at hCol; subst ins; simp at hMem
  · intro alt rest altIH restIH ins hCol hMem
    simp only [Fir.Wasm.collectLocalKindInsertionsAlts, Bind.bind, Except.bind] at hCol
    cases ha : Fir.Wasm.collectLocalKindInsertions alt.getCode with
    | error _ => simp [ha] at hCol
    | ok cur =>
        simp only [ha] at hCol
        cases hr : Fir.Wasm.collectLocalKindInsertionsAlts rest with
        | error _ => simp [hr] at hCol
        | ok tail =>
            simp only [hr, pure, Except.pure, Except.ok.injEq] at hCol
            subst ins
            unfold BoundAsUSizeInAlts
            rcases List.mem_append.mp hMem with hC | hT
            · exact Or.inl (altIH cur ha hC)
            · exact Or.inr (restIH tail hr hT)

private theorem collectEffectiveLocalKindUpdates_mem_usize
    (program : ImpureProgram) (code : LCNF.Code .impure)
    (updates : List (FVarId × AbiKind))
    (hCol : Fir.Wasm.collectEffectiveLocalKindUpdates program code = .ok updates)
    (id : FVarId) (hMem : (id, AbiKind.usize) ∈ updates) :
    BoundAsUSizeInCode id.name code := by
  revert updates hCol hMem
  apply Fir.Wasm.collectEffectiveLocalKindUpdates.induct
    (motive1 := fun c => ∀ upd,
      Fir.Wasm.collectEffectiveLocalKindUpdates program c = .ok upd →
      (id, AbiKind.usize) ∈ upd → BoundAsUSizeInCode id.name c)
    (motive2 := fun alts => ∀ upd,
      Fir.Wasm.collectEffectiveLocalKindUpdatesAlts program alts = .ok upd →
      (id, AbiKind.usize) ∈ upd → BoundAsUSizeInAlts id.name alts)
  · intro d k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates, Bind.bind, Except.bind] at hCol
    cases hk : Fir.Wasm.effectiveLetValueKind program d with
    | error _ => simp [hk] at hCol
    | ok kind =>
        simp only [hk] at hCol
        cases hr : Fir.Wasm.collectEffectiveLocalKindUpdates program k with
        | error _ => simp [hr] at hCol
        | ok rest =>
            simp only [hr, pure, Except.pure, Except.ok.injEq] at hCol
            subst upd
            unfold BoundAsUSizeInCode
            rcases List.mem_cons.mp hMem with hHead | hTail
            · injection hHead with hId hK
              subst hId; subst hK
              exact Or.inl ⟨rfl, effectiveLetValueKind_eq_usize_imp hk⟩
            · exact Or.inr (ih rest hr hTail)
  · intro d k bodyIH kIH upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates, Bind.bind, Except.bind] at hCol
    cases hb : Fir.Wasm.collectEffectiveLocalKindUpdates program d.value with
    | error _ => simp [hb] at hCol
    | ok body =>
        simp only [hb] at hCol
        cases hr : Fir.Wasm.collectEffectiveLocalKindUpdates program k with
        | error _ => simp [hr] at hCol
        | ok rest =>
            simp only [hr, pure, Except.pure, Except.ok.injEq] at hCol
            subst upd
            unfold BoundAsUSizeInCode
            rcases List.mem_append.mp hMem with hB | hR
            · exact Or.inr (Or.inl (bodyIH body hb hB))
            · exact Or.inr (Or.inr (kIH rest hr hR))
  · intro cs altsIH upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact altsIH upd hCol hMem
  · intro _ _ _ k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact ih upd hCol hMem
  · intro _ _ _ k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact ih upd hCol hMem
  · intro _ _ _ _ _ k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact ih upd hCol hMem
  · intro _ _ k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact ih upd hCol hMem
  · intro _ _ _ _ k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact ih upd hCol hMem
  · intro _ _ _ _ _ k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact ih upd hCol hMem
  · intro _ k ih upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol
    unfold BoundAsUSizeInCode
    exact ih upd hCol hMem
  · intro _ _ upd hCol hMem
    simp [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol; subst upd; simp at hMem
  · intro _ upd hCol hMem
    simp [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol; subst upd; simp at hMem
  · intro _ upd hCol hMem
    simp [Fir.Wasm.collectEffectiveLocalKindUpdates] at hCol; subst upd; simp at hMem
  · intro upd hCol hMem
    simp [Fir.Wasm.collectEffectiveLocalKindUpdatesAlts] at hCol; subst upd; simp at hMem
  · intro alt rest altIH restIH upd hCol hMem
    simp only [Fir.Wasm.collectEffectiveLocalKindUpdatesAlts, Bind.bind, Except.bind] at hCol
    cases ha : Fir.Wasm.collectEffectiveLocalKindUpdates program alt.getCode with
    | error _ => simp [ha] at hCol
    | ok cur =>
        simp only [ha] at hCol
        cases hr : Fir.Wasm.collectEffectiveLocalKindUpdatesAlts program rest with
        | error _ => simp [hr] at hCol
        | ok tail =>
            simp only [hr, pure, Except.pure, Except.ok.injEq] at hCol
            subst upd
            unfold BoundAsUSizeInAlts
            rcases List.mem_append.mp hMem with hC | hT
            · exact Or.inl (altIH cur ha hC)
            · exact Or.inr (restIH tail hr hT)

private theorem applyLocalKindInsertions_mem_imp
    {locals : LocalKinds} {insertions : List (FVarId × AbiKind)}
    {id : FVarId} {k : AbiKind}
    (h : (id, k) ∈ Fir.Wasm.applyLocalKindInsertions locals insertions) :
    (id, k) ∈ locals ∨ (id, k) ∈ insertions := by
  induction insertions generalizing locals with
  | nil => exact Or.inl h
  | cons ins rest ih =>
      obtain ⟨fvar, kind⟩ := ins
      change (id, k) ∈ Fir.Wasm.applyLocalKindInsertions
          (Fir.Wasm.insertLocal locals fvar kind) rest at h
      rcases ih h with hAcc | hRest
      · rcases mem_insertLocal_imp hAcc with ⟨rfl, rfl⟩ | hOld
        · exact Or.inr (by simp)
        · exact Or.inl hOld
      · exact Or.inr (by simp [hRest])

private theorem applyEffectiveLocalKindUpdates_mem_imp
    {locals : LocalKinds} {updates : List (FVarId × AbiKind)}
    {id : FVarId} {k : AbiKind}
    (h : (id, k) ∈ Fir.Wasm.applyEffectiveLocalKindUpdates locals updates) :
    (id, k) ∈ locals ∨ ∃ id', id'.name = id.name ∧ (id', k) ∈ updates := by
  induction updates generalizing locals with
  | nil => exact Or.inl h
  | cons upd rest ih =>
      obtain ⟨fvar, kind⟩ := upd
      change (id, k) ∈ Fir.Wasm.applyEffectiveLocalKindUpdates
          (locals.map fun entry =>
            if Fir.Wasm.sameFVar entry.fst fvar then (entry.fst, kind) else entry)
          rest at h
      rcases ih h with hAcc | hRest
      · obtain ⟨entry, hEntryMem, hEntryEq⟩ := List.mem_map.mp hAcc
        by_cases hSame : Fir.Wasm.sameFVar entry.fst fvar = true
        · simp only [hSame, ↓reduceIte, Prod.mk.injEq] at hEntryEq
          rcases hEntryEq with ⟨hIdEq, hKEq⟩
          subst hIdEq; subst hKEq
          have hName : fvar.name = entry.fst.name :=
            (beq_iff_eq.mp hSame).symm
          exact Or.inr ⟨fvar, hName, by simp⟩
        · simp only [hSame, Bool.false_eq_true, ↓reduceIte] at hEntryEq
          subst hEntryEq
          exact Or.inl hEntryMem
      · rcases hRest with ⟨id', hName, hIn⟩
        exact Or.inr ⟨id', hName, by simp [hIn]⟩

mutual
/-- Every binder inside `c` whose name satisfies `isUSize` has source type
classifying to `.usize`. -/
private def BindersRespectUSize (isUSize : Name → Prop) : LCNF.Code .impure → Prop
  | .let d k =>
      (isUSize d.fvarId.name → Fir.Wasm.abiKind? d.type = .ok (some .usize)) ∧
        BindersRespectUSize isUSize k
  | .jp d k =>
      (∀ p ∈ d.params.toList,
          isUSize p.fvarId.name → Fir.Wasm.abiKind? p.type = .ok (some .usize)) ∧
        BindersRespectUSize isUSize d.value ∧
        BindersRespectUSize isUSize k
  | .cases cs => BindersRespectUSizeAlts isUSize cs.alts.toList
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k =>
      BindersRespectUSize isUSize k
  | .fun _ _ h => nomatch h
  | .jmp _ _ | .return _ | .unreach _ => True
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | apply code_jp_value_sizeOf_lt
    | apply code_cases_alts_sizeOf_lt

private def BindersRespectUSizeAlts (isUSize : Name → Prop) : List (LCNF.Alt .impure) → Prop
  | [] => True
  | alt :: rest => BindersRespectUSize isUSize alt.getCode ∧ BindersRespectUSizeAlts isUSize rest
termination_by alts => sizeOf alts
decreasing_by
  · exact alt_getCode_sizeOf_lt_cons alt rest
  · simp_wf
end

private theorem bindersRespectUSizeAlts_iff (isUSize : Name → Prop)
    (alts : List (LCNF.Alt .impure)) :
    BindersRespectUSizeAlts isUSize alts ↔
      ∀ alt ∈ alts, BindersRespectUSize isUSize alt.getCode := by
  induction alts with
  | nil => simp [BindersRespectUSizeAlts]
  | cons alt rest ih =>
      simp only [BindersRespectUSizeAlts, ih, List.mem_cons, forall_eq_or_imp]

private theorem bindersRespectUSize_mono {p q : Name → Prop} {code : LCNF.Code .impure}
    (hImp : ∀ n, p n → q n) (hq : BindersRespectUSize q code) :
    BindersRespectUSize p code := by
  revert hq
  apply BindersRespectUSize.induct
    (motive1 := fun c => BindersRespectUSize q c → BindersRespectUSize p c)
    (motive2 := fun alts => BindersRespectUSizeAlts q alts → BindersRespectUSizeAlts p alts)
  · intro d k ih hq
    unfold BindersRespectUSize at hq ⊢
    exact ⟨fun hp => hq.1 (hImp _ hp), ih hq.2⟩
  · intro d k ihVal ihK hq
    unfold BindersRespectUSize at hq ⊢
    exact ⟨fun param hmem hp => hq.1 param hmem (hImp _ hp), ihVal hq.2.1, ihK hq.2.2⟩
  · intro cs ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ _ _ k ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ _ _ k ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ _ _ _ _ k ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ _ k ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ _ _ _ k ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ _ _ _ _ k ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ k ih hq; unfold BindersRespectUSize at hq ⊢; exact ih hq
  · intro _ _ _; simp [BindersRespectUSize]
  · intro _ _; simp [BindersRespectUSize]
  · intro _ _; simp [BindersRespectUSize]
  · intro _; simp [BindersRespectUSizeAlts]
  · intro alt rest ihAlt ihRest hq
    unfold BindersRespectUSizeAlts at hq ⊢
    exact ⟨ihAlt hq.1, ihRest hq.2⟩

private theorem param_eq_of_pairwise_name
    (ps : List (LCNF.Param .impure))
    (hpw : List.Pairwise (fun a b => a.name ≠ b.name) (ps.map (·.fvarId)))
    {a b : LCNF.Param .impure} (ha : a ∈ ps) (hb : b ∈ ps)
    (hEq : a.fvarId.name = b.fvarId.name) : a = b := by
  induction ps with
  | nil => cases ha
  | cons hd tl ih =>
      simp only [List.map_cons, List.pairwise_cons] at hpw
      rcases List.mem_cons.mp ha with rfl | haT
      · rcases List.mem_cons.mp hb with rfl | hbT
        · rfl
        · exact False.elim (hpw.1 b.fvarId (List.mem_map.mpr ⟨b, hbT, rfl⟩) hEq)
      · rcases List.mem_cons.mp hb with rfl | hbT
        · exact False.elim (hpw.1 a.fvarId (List.mem_map.mpr ⟨a, haT, rfl⟩) hEq.symm)
        · exact ih hpw.2 haT hbT

private theorem bindersRespectUSize_of_hygiene
    (code : LCNF.Code .impure)
    (extra : Name → Prop)
    (hExtraDisjoint : ∀ id ∈ Fir.LeanIR.ImpureHygiene.codeBinders code, ¬ extra id.name)
    (hUnique : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
      (Fir.LeanIR.ImpureHygiene.codeBinders code)) :
    BindersRespectUSize (fun n => extra n ∨ BoundAsUSizeInCode n code) code := by
  revert extra hExtraDisjoint hUnique
  apply BoundAsUSizeInCode.induct
    (motive1 := fun c => ∀ (extra : Name → Prop),
      (∀ id ∈ Fir.LeanIR.ImpureHygiene.codeBinders c, ¬ extra id.name) →
      Fir.LeanIR.ImpureHygiene.BinderNamesUnique
        (Fir.LeanIR.ImpureHygiene.codeBinders c) →
      BindersRespectUSize (fun n => extra n ∨ BoundAsUSizeInCode n c) c)
    (motive2 := fun alts => ∀ (extra : Name → Prop),
      (∀ id ∈ Fir.LeanIR.ImpureHygiene.altsBinders alts, ¬ extra id.name) →
      Fir.LeanIR.ImpureHygiene.BinderNamesUnique
        (Fir.LeanIR.ImpureHygiene.altsBinders alts) →
      BindersRespectUSizeAlts (fun n => extra n ∨ BoundAsUSizeInAlts n alts) alts)
  · intro d k ih extra hExtraDisjoint hUnique
    unfold BindersRespectUSize
    have hCons : (∀ a' ∈ Fir.LeanIR.ImpureHygiene.codeBinders k, d.fvarId.name ≠ a'.name) ∧
        List.Pairwise (fun a b => a.name ≠ b.name) (Fir.LeanIR.ImpureHygiene.codeBinders k) := by
      simpa [Fir.LeanIR.ImpureHygiene.BinderNamesUnique,
        Fir.LeanIR.ImpureHygiene.codeBinders, List.pairwise_cons] using hUnique
    constructor
    · intro hUSize
      rcases hUSize with hEx | hBound
      · exact False.elim (hExtraDisjoint d.fvarId
          (by simp [Fir.LeanIR.ImpureHygiene.codeBinders]) hEx)
      · unfold BoundAsUSizeInCode at hBound
        rcases hBound with ⟨_, hAbi⟩ | hK
        · exact hAbi
        · obtain ⟨id, hIdMem, hIdName⟩ := boundAsUSizeInCode_mem_codeBinders hK
          exact False.elim (hCons.1 id hIdMem hIdName.symm)
    · have ihK := ih
        (fun n => extra n ∨ (d.fvarId.name = n ∧ Fir.Wasm.abiKind? d.type = .ok (some .usize)))
        (fun id hIdMem hEx => by
          rcases hEx with hE | ⟨hD, _⟩
          · exact hExtraDisjoint id (by simp [Fir.LeanIR.ImpureHygiene.codeBinders, hIdMem]) hE
          · exact hCons.1 id hIdMem hD)
        hCons.2
      exact bindersRespectUSize_mono (fun n hn => by
        rcases hn with hE | hB
        · exact Or.inl (Or.inl hE)
        · unfold BoundAsUSizeInCode at hB
          rcases hB with hD | hK
          · exact Or.inl (Or.inr hD)
          · exact Or.inr hK) ihK
  · intro d k ihVal ihK extra hExtraDisjoint hUnique
    unfold BindersRespectUSize
    have hAll : List.Pairwise (fun a b => a.name ≠ b.name)
        (d.fvarId :: (Fir.LeanIR.ImpureHygiene.paramIds d.params ++
          Fir.LeanIR.ImpureHygiene.codeBinders d.value ++
          Fir.LeanIR.ImpureHygiene.codeBinders k)) := by
      simpa [Fir.LeanIR.ImpureHygiene.BinderNamesUnique,
        Fir.LeanIR.ImpureHygiene.codeBinders, List.append_assoc] using hUnique
    have hTail := (List.pairwise_cons.mp hAll).2
    have hApp1 := List.pairwise_append.mp hTail
    have hApp2 := List.pairwise_append.mp hApp1.1
    have hParamsUnique := hApp2.1
    have hValUnique := hApp2.2.1
    have hKUnique := hApp1.2.1
    have hParamDisjVal := hApp2.2.2
    have hParamValDisjK := hApp1.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro p hpMem hUSize
      have hpIdMem : p.fvarId ∈ Fir.LeanIR.ImpureHygiene.paramIds d.params :=
        List.mem_map.mpr ⟨p, hpMem, rfl⟩
      rcases hUSize with hEx | hBound
      · exact False.elim (hExtraDisjoint p.fvarId (by
          simp [Fir.LeanIR.ImpureHygiene.codeBinders, hpIdMem]) hEx)
      · unfold BoundAsUSizeInCode at hBound
        rcases hBound with ⟨q, hqMem, hqName, hqAbi⟩ | hVal | hK
        · have hSameParam := param_eq_of_pairwise_name d.params.toList
            (by simpa [Fir.LeanIR.ImpureHygiene.paramIds] using hParamsUnique)
            hqMem hpMem hqName
          subst hSameParam
          exact hqAbi
        · obtain ⟨id, hIdMem, hIdName⟩ := boundAsUSizeInCode_mem_codeBinders hVal
          exact False.elim (hParamDisjVal p.fvarId hpIdMem id hIdMem hIdName.symm)
        · obtain ⟨id, hIdMem, hIdName⟩ := boundAsUSizeInCode_mem_codeBinders hK
          exact False.elim (hParamValDisjK p.fvarId (List.mem_append_left _ hpIdMem)
            id hIdMem hIdName.symm)
    · have ihV := ihVal
        (fun n => extra n ∨
          (∃ p ∈ d.params.toList,
            p.fvarId.name = n ∧ Fir.Wasm.abiKind? p.type = .ok (some .usize)) ∨
          BoundAsUSizeInCode n k)
        (fun id hIdMem hEx => by
          rcases hEx with hE | ⟨p, hpMem, hpName, _⟩ | hK
          · exact hExtraDisjoint id (by
              simp [Fir.LeanIR.ImpureHygiene.codeBinders, hIdMem]) hE
          · exact hParamDisjVal p.fvarId (List.mem_map.mpr ⟨p, hpMem, rfl⟩) id hIdMem hpName
          · obtain ⟨id', hId'Mem, hId'Name⟩ := boundAsUSizeInCode_mem_codeBinders hK
            exact hParamValDisjK id (List.mem_append_right _ hIdMem) id' hId'Mem hId'Name.symm)
        hValUnique
      exact bindersRespectUSize_mono (fun n hn => by
        rcases hn with hE | hB
        · exact Or.inl (Or.inl hE)
        · unfold BoundAsUSizeInCode at hB
          rcases hB with hP | hV | hK
          · exact Or.inl (Or.inr (Or.inl hP))
          · exact Or.inr hV
          · exact Or.inl (Or.inr (Or.inr hK))) ihV
    · have ihC := ihK
        (fun n => extra n ∨
          (∃ p ∈ d.params.toList,
            p.fvarId.name = n ∧ Fir.Wasm.abiKind? p.type = .ok (some .usize)) ∨
          BoundAsUSizeInCode n d.value)
        (fun id hIdMem hEx => by
          rcases hEx with hE | ⟨p, hpMem, hpName, _⟩ | hV
          · exact hExtraDisjoint id (by
              simp [Fir.LeanIR.ImpureHygiene.codeBinders, hIdMem]) hE
          · exact hParamValDisjK p.fvarId
              (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpMem, rfl⟩)) id hIdMem hpName
          · obtain ⟨id', hId'Mem, hId'Name⟩ := boundAsUSizeInCode_mem_codeBinders hV
            exact hParamValDisjK id' (List.mem_append_right _ hId'Mem) id hIdMem hId'Name)
        hKUnique
      exact bindersRespectUSize_mono (fun n hn => by
        rcases hn with hE | hB
        · exact Or.inl (Or.inl hE)
        · unfold BoundAsUSizeInCode at hB
          rcases hB with hP | hV | hK
          · exact Or.inl (Or.inr (Or.inl hP))
          · exact Or.inl (Or.inr (Or.inr hV))
          · exact Or.inr hK) ihC
  · intro cs ih extra hExtraDisjoint hUnique
    unfold BindersRespectUSize
    have hRes := ih extra
      (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hExtraDisjoint)
      (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hUnique)
    simpa [BoundAsUSizeInCode] using hRes
  · intro _ _ _ k ih extra hE hU
    unfold BindersRespectUSize
    exact bindersRespectUSize_mono (fun n hn => by
      rcases hn with h | h; exact Or.inl h; unfold BoundAsUSizeInCode at h; exact Or.inr h)
      (ih extra (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hE)
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hU))
  · intro _ _ _ k ih extra hE hU
    unfold BindersRespectUSize
    exact bindersRespectUSize_mono (fun n hn => by
      rcases hn with h | h; exact Or.inl h; unfold BoundAsUSizeInCode at h; exact Or.inr h)
      (ih extra (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hE)
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hU))
  · intro _ _ _ _ _ k ih extra hE hU
    unfold BindersRespectUSize
    exact bindersRespectUSize_mono (fun n hn => by
      rcases hn with h | h; exact Or.inl h; unfold BoundAsUSizeInCode at h; exact Or.inr h)
      (ih extra (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hE)
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hU))
  · intro _ _ k ih extra hE hU
    unfold BindersRespectUSize
    exact bindersRespectUSize_mono (fun n hn => by
      rcases hn with h | h; exact Or.inl h; unfold BoundAsUSizeInCode at h; exact Or.inr h)
      (ih extra (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hE)
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hU))
  · intro _ _ _ _ k ih extra hE hU
    unfold BindersRespectUSize
    exact bindersRespectUSize_mono (fun n hn => by
      rcases hn with h | h; exact Or.inl h; unfold BoundAsUSizeInCode at h; exact Or.inr h)
      (ih extra (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hE)
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hU))
  · intro _ _ _ _ _ k ih extra hE hU
    unfold BindersRespectUSize
    exact bindersRespectUSize_mono (fun n hn => by
      rcases hn with h | h; exact Or.inl h; unfold BoundAsUSizeInCode at h; exact Or.inr h)
      (ih extra (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hE)
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hU))
  · intro _ k ih extra hE hU
    unfold BindersRespectUSize
    exact bindersRespectUSize_mono (fun n hn => by
      rcases hn with h | h; exact Or.inl h; unfold BoundAsUSizeInCode at h; exact Or.inr h)
      (ih extra (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hE)
        (by simpa [Fir.LeanIR.ImpureHygiene.codeBinders] using hU))
  · intro _ _ _ _ _; simp [BindersRespectUSize]
  · intro _ _ _ _; simp [BindersRespectUSize]
  · intro _ _ _ _; simp [BindersRespectUSize]
  · intro _ _ _; simp [BindersRespectUSizeAlts]
  · intro alt rest ihAlt ihRest extra hExtraDisjoint hUnique
    rw [altsBinders_cons] at hExtraDisjoint hUnique
    have hSplit := List.pairwise_append.mp hUnique
    have hMemRestBinders : ∀ {name}, BoundAsUSizeInAlts name rest →
        ∃ id ∈ Fir.LeanIR.ImpureHygiene.altsBinders rest, id.name = name := by
      intro name hIn
      obtain ⟨b, hbMem, hbBound⟩ := (boundAsUSizeInAlts_iff name rest).mp hIn
      obtain ⟨id, hIdMem, hIdName⟩ := boundAsUSizeInCode_mem_codeBinders hbBound
      refine ⟨id, ?_, hIdName⟩
      clear ihAlt ihRest hExtraDisjoint hUnique hSplit hIn hbBound
      induction rest with
      | nil => cases hbMem
      | cons r rs ih =>
          rw [altsBinders_cons, List.mem_append]
          rcases List.mem_cons.mp hbMem with rfl | hbT
          · exact Or.inl hIdMem
          · exact Or.inr (ih hbT)
    unfold BindersRespectUSizeAlts
    constructor
    · have ihA := ihAlt (fun n => extra n ∨ BoundAsUSizeInAlts n rest)
        (fun id hIdMem hEx => by
          rcases hEx with hE | hR
          · exact hExtraDisjoint id (List.mem_append_left _ hIdMem) hE
          · obtain ⟨id2, hId2Mem, hId2Name⟩ := hMemRestBinders hR
            exact hSplit.2.2 id hIdMem id2 hId2Mem hId2Name.symm)
        hSplit.1
      exact bindersRespectUSize_mono (fun n hn => by
        rcases hn with hE | hB
        · exact Or.inl (Or.inl hE)
        · unfold BoundAsUSizeInAlts at hB
          rcases hB with hA | hR
          · exact Or.inr hA
          · exact Or.inl (Or.inr hR)) ihA
    · have ihR := ihRest (fun n => extra n ∨ BoundAsUSizeInCode n alt.getCode)
        (fun id hIdMem hEx => by
          rcases hEx with hE | hA
          · exact hExtraDisjoint id (List.mem_append_right _ hIdMem) hE
          · obtain ⟨id1, hId1Mem, hId1Name⟩ := boundAsUSizeInCode_mem_codeBinders hA
            exact hSplit.2.2 id1 hId1Mem id hIdMem hId1Name)
        hSplit.2.1
      have hMonoAlts : ∀ {p q : Name → Prop} {alts : List (LCNF.Alt .impure)},
          (∀ n, p n → q n) → BindersRespectUSizeAlts q alts →
          BindersRespectUSizeAlts p alts := by
        intro p q alts hImp hq
        rw [bindersRespectUSizeAlts_iff] at hq ⊢
        intro a ha
        exact bindersRespectUSize_mono hImp (hq a ha)
      exact hMonoAlts (fun n hn => by
        rcases hn with hE | hB
        · exact Or.inl (Or.inl hE)
        · unfold BoundAsUSizeInAlts at hB
          rcases hB with hA | hR
          · exact Or.inl (Or.inr hA)
          · exact Or.inr hR) ihR

/-! ## 4. Lowering helper instructions only emit `HostedEmittedRuntimeOp` -/

private theorem compileArg_onlyHostedRuntime
    {ctx : Fir.Wasm.Context} {arg : LCNF.Arg .impure}
    {instrs : List Instruction} {k : AbiKind}
    (h : Fir.Wasm.compileArg ctx arg = .ok (instrs, k)) :
    onlyHostedRuntime instrs := by
  unfold Fir.Wasm.compileArg at h
  cases arg with
  | erased =>
      cases h; simp [onlyHostedRuntime]
  | fvar id =>
      cases hf : Fir.Wasm.findLocalKind? ctx.localKinds id with
      | none => simp [hf] at h
      | some kind =>
          simp [hf] at h; rcases h with ⟨rfl, rfl⟩
          simp [onlyHostedRuntime]
  | type _ hImp => nomatch hImp

private theorem compileArgs_onlyHostedRuntime
    {ctx : Fir.Wasm.Context} {args : Array (LCNF.Arg .impure)}
    {instrs : List Instruction} {ks : Array AbiKind}
    (h : Fir.Wasm.compileArgs ctx args = .ok (instrs, ks)) :
    onlyHostedRuntime instrs := by
  unfold Fir.Wasm.compileArgs at h
  rw [← Array.foldlM_toList] at h
  have go : ∀ (xs : List (LCNF.Arg .impure)) (acc : List Instruction) (ks0 : Array AbiKind),
      onlyHostedRuntime acc →
      xs.foldlM (fun (p : List Instruction × Array AbiKind) arg => do
        let (a, k) ← Fir.Wasm.compileArg ctx arg
        return (p.1 ++ a, p.2.push k)) (acc, ks0) = .ok (instrs, ks) →
      onlyHostedRuntime instrs := by
    intro xs
    induction xs with
    | nil =>
        intro acc ks0 hAcc hFold
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFold
        rcases hFold with ⟨rfl, _⟩
        exact hAcc
    | cons a rest ih =>
        intro acc ks0 hAcc hFold
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
        cases ha : Fir.Wasm.compileArg ctx a with
        | error _ => simp [ha] at hFold
        | ok pair =>
            obtain ⟨ai, ak⟩ := pair
            simp only [ha, pure, Except.pure] at hFold
            exact ih (acc ++ ai) (ks0.push ak)
              (onlyHostedRuntime_append hAcc (compileArg_onlyHostedRuntime ha)) hFold
  exact go args.toList [] #[] onlyHostedRuntime_nil h

private theorem compileDeclarationArgument_onlyHostedRuntime
    {ctx : Fir.Wasm.Context} {param : LCNF.Param .impure} {arg : LCNF.Arg .impure}
    {instrs : List Instruction} {k : AbiKind}
    (h : Fir.Wasm.compileDeclarationArgument ctx param arg = .ok (instrs, k)) :
    onlyHostedRuntime instrs := by
  unfold Fir.Wasm.compileDeclarationArgument at h
  cases ha : Fir.Wasm.compileArg ctx arg with
  | error _ => simp [ha, Bind.bind, Except.bind] at h
  | ok pair =>
      obtain ⟨ai, ak⟩ := pair
      simp only [ha, Bind.bind, Except.bind] at h
      cases hk : Fir.Wasm.checkedAbiKind? param.type with
      | error _ => simp [hk] at h
      | ok opt =>
          cases opt with
          | none =>
              simp [hk, pure, Except.pure] at h
              rcases h with ⟨rfl, _⟩; simp [onlyHostedRuntime]
          | some _ =>
              simp [hk, pure, Except.pure] at h
              rcases h with ⟨rfl, _⟩
              exact compileArg_onlyHostedRuntime ha

private theorem compileDeclarationArguments_onlyHostedRuntime
    {ctx : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)} {instrs : List Instruction} {ks : Array AbiKind}
    (h : Fir.Wasm.compileDeclarationArguments ctx target args = .ok (instrs, ks)) :
    onlyHostedRuntime instrs := by
  unfold Fir.Wasm.compileDeclarationArguments at h
  split at h
  · simp [throw, throwThe, Bind.bind, Except.bind] at h
  · rw [← Array.foldlM_toList] at h
    have go : ∀ (xs : List (LCNF.Param .impure × LCNF.Arg .impure))
        (acc : List Instruction) (ks0 : Array AbiKind),
        onlyHostedRuntime acc →
        xs.foldlM (fun (p : List Instruction × Array AbiKind) pair => do
          let expected ← Fir.Wasm.checkedDeclarationParamKind ctx.program target pair.fst
          let (argument, actual) ← Fir.Wasm.compileDeclarationArgument ctx pair.fst pair.snd
          unless actual.leanCompatible expected do
            throw (CompileError.malformed
              "named-call argument is not Lean-compatible with its parameter ABI")
          return (p.1 ++ argument, p.2.push actual)) (acc, ks0) = .ok (instrs, ks) →
        onlyHostedRuntime instrs := by
      intro xs
      induction xs with
      | nil =>
          intro acc ks0 hAcc hFold
          simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFold
          rcases hFold with ⟨rfl, _⟩; exact hAcc
      | cons pair rest ih =>
          intro acc ks0 hAcc hFold
          simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
          cases he : Fir.Wasm.checkedDeclarationParamKind ctx.program target pair.fst with
          | error _ => simp [he] at hFold
          | ok expected =>
              simp only [he] at hFold
              cases ha : Fir.Wasm.compileDeclarationArgument ctx pair.fst pair.snd with
              | error _ => simp [ha] at hFold
              | ok res =>
                  obtain ⟨ai, ak⟩ := res
                  simp only [ha] at hFold
                  cases hc : ak.leanCompatible expected with
                  | false => simp [hc, throw, throwThe] at hFold
                  | true =>
                      simp only [hc, ↓reduceIte, pure, Except.pure] at hFold
                      exact ih (acc ++ ai) (ks0.push ak)
                        (onlyHostedRuntime_append hAcc
                          (compileDeclarationArgument_onlyHostedRuntime ha)) hFold
    exact go (target.params.zip args).toList [] #[] onlyHostedRuntime_nil h

private theorem compilePartialArguments_onlyHostedRuntime
    {ctx : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)} {instrs : List Instruction} {ks : Array AbiKind}
    (h : Fir.Wasm.compilePartialArguments ctx target args = .ok (instrs, ks)) :
    onlyHostedRuntime instrs := by
  unfold Fir.Wasm.compilePartialArguments at h
  split at h
  · simp [throw, throwThe, Bind.bind, Except.bind] at h
  · simp only [Bind.bind, Except.bind] at h
    cases hk : Fir.Wasm.checkedDeclarationParameterKinds ctx.program target with
    | error _ => simp [hk] at h
    | ok expectedKinds =>
        simp only [hk] at h
        rw [← Array.foldlM_toList] at h
        have go : ∀ (xs : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
            (acc : List Instruction) (ks0 : Array AbiKind),
            onlyHostedRuntime acc →
            xs.foldlM (fun (p : List Instruction × Array AbiKind) pair => do
              let (argument, kind) ←
                Fir.Wasm.compilePartialArgument ctx pair.fst.fst pair.snd pair.fst.snd
              return (p.1 ++ argument, p.2.push kind)) (acc, ks0) = .ok (instrs, ks) →
            onlyHostedRuntime instrs := by
          intro xs
          induction xs with
          | nil =>
              intro acc ks0 hAcc hFold
              simp only [List.foldlM_nil, pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hFold
              rcases hFold with ⟨rfl, _⟩; exact hAcc
          | cons pair rest ih =>
              intro acc ks0 hAcc hFold
              simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
              cases hp : Fir.Wasm.compilePartialArgument ctx pair.fst.fst pair.snd pair.fst.snd with
              | error _ => simp [hp] at hFold
              | ok res =>
                  obtain ⟨ai, ak⟩ := res
                  simp only [hp, pure, Except.pure] at hFold
                  have hAi : onlyHostedRuntime ai := by
                    unfold Fir.Wasm.compilePartialArgument at hp
                    cases ha : Fir.Wasm.compileDeclarationArgument ctx pair.fst.fst pair.fst.snd with
                    | error _ => simp [ha, Bind.bind, Except.bind] at hp
                    | ok r =>
                        obtain ⟨ai', ak'⟩ := r
                        simp only [ha, Bind.bind, Except.bind] at hp
                        split at hp
                        · simp [throw, throwThe] at hp
                        · simp [pure, Except.pure] at hp
                          rcases hp with ⟨rfl, _⟩
                          exact compileDeclarationArgument_onlyHostedRuntime ha
                  exact ih (acc ++ ai) (ks0.push ak)
                    (onlyHostedRuntime_append hAcc hAi) hFold
        exact go (((target.params.extract 0 args.size).zip args).zip
          (expectedKinds.extract 0 args.size)).toList [] #[] onlyHostedRuntime_nil h

private theorem compileJump_onlyHostedRuntime
    {ctx : Fir.Wasm.Context} {fvarId : FVarId} {args : Array (LCNF.Arg .impure)}
    {instrs : List Instruction}
    (h : Fir.Wasm.compileJump ctx fvarId args = .ok instrs) :
    onlyHostedRuntime instrs := by
  unfold Fir.Wasm.compileJump at h
  cases hjp : Fir.Wasm.findJoinPoint? ctx.joins fvarId with
  | none => simp [hjp, throw, throwThe] at h
  | some decl =>
      simp only [hjp] at h
      split at h
      · simp [throw, throwThe, Bind.bind, Except.bind] at h
      · obtain ⟨arguments, hFold, hRest⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at hRest
        subst instrs
        have hArgs : onlyHostedRuntime arguments := by
          rw [← Array.foldlM_toList] at hFold
          have go : ∀ (xs : List (LCNF.Param .impure × LCNF.Arg .impure))
              (acc : List Instruction),
              onlyHostedRuntime acc →
              xs.foldlM (fun instructions pair => do
                let expected ← Fir.Wasm.checkedJoinParamKind decl pair.fst
                let (argument, actual) ←
                  match pair.snd, expected with
                  | .erased, .object => pure ([Instruction.i32Const .object 0], AbiKind.object)
                  | arg@(.fvar fvarId), .object =>
                      let compiled@(_, actual) ← Fir.Wasm.compileArg ctx arg
                      if actual == AbiKind.tobject && Fir.Wasm.guardedObjectJoinParam decl pair.fst then
                        pure ([Instruction.localGetObject fvarId], AbiKind.object)
                      else pure compiled
                  | arg, _ => Fir.Wasm.compileArg ctx arg
                unless actual.leanCompatible expected do
                  throw (CompileError.malformed
                    "jump argument is not Lean-compatible with its join parameter ABI")
                return instructions ++ argument) acc = .ok arguments →
              onlyHostedRuntime arguments := by
            intro xs
            induction xs with
            | nil =>
                intro acc hAcc hF
                simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
                subst arguments; exact hAcc
            | cons pair rest ih =>
                intro acc hAcc hF
                rw [List.foldlM_cons] at hF
                obtain ⟨next, hStep, hTail⟩ := except_bind_ok hF
                obtain ⟨expected, _, hStep⟩ := except_bind_ok hStep
                have hNext : onlyHostedRuntime next := by
                  cases harg : pair.snd with
                  | type _ hImp => nomatch hImp
                  | erased =>
                      cases expected <;>
                        simp only [harg] at hStep
                      case object =>
                        obtain ⟨res, hP, hAfter⟩ := except_bind_ok hStep
                        simp only [pure, Except.pure, Except.ok.injEq] at hP
                        subst res
                        split at hAfter
                        · simp only [pure, Except.pure, Except.ok.injEq] at hAfter
                          subst next
                          exact onlyHostedRuntime_append hAcc (by simp [onlyHostedRuntime])
                        · simp [throw, throwThe, Bind.bind, Except.bind] at hAfter
                      all_goals
                        obtain ⟨res, hArg, hAfter⟩ := except_bind_ok hStep
                        split at hAfter
                        · simp only [pure, Except.pure, Except.ok.injEq] at hAfter
                          subst next
                          exact onlyHostedRuntime_append hAcc (compileArg_onlyHostedRuntime hArg)
                        · simp [throw, throwThe, Bind.bind, Except.bind] at hAfter
                  | fvar id =>
                      cases expected with
                      | object =>
                          simp only [harg] at hStep
                          obtain ⟨res, hArg, hAfter⟩ := except_bind_ok hStep
                          split at hAfter
                          · obtain ⟨res2, hP2, hAfter2⟩ := except_bind_ok hAfter
                            simp only [pure, Except.pure, Except.ok.injEq] at hP2
                            subst res2
                            split at hAfter2
                            · simp only [pure, Except.pure, Except.ok.injEq] at hAfter2
                              subst next
                              exact onlyHostedRuntime_append hAcc (by simp [onlyHostedRuntime])
                            · simp [throw, throwThe, Bind.bind, Except.bind] at hAfter2
                          · obtain ⟨res2, hP2, hAfter2⟩ := except_bind_ok hAfter
                            simp only [pure, Except.pure, Except.ok.injEq] at hP2
                            subst res2
                            split at hAfter2
                            · simp only [pure, Except.pure, Except.ok.injEq] at hAfter2
                              subst next
                              exact onlyHostedRuntime_append hAcc (compileArg_onlyHostedRuntime hArg)
                            · simp [throw, throwThe, Bind.bind, Except.bind] at hAfter2
                      | _ =>
                          simp only [harg] at hStep
                          obtain ⟨res, hArg, hAfter⟩ := except_bind_ok hStep
                          split at hAfter
                          · simp only [pure, Except.pure, Except.ok.injEq] at hAfter
                            subst next
                            exact onlyHostedRuntime_append hAcc (compileArg_onlyHostedRuntime hArg)
                          · simp [throw, throwThe, Bind.bind, Except.bind] at hAfter
                exact ih next hNext hTail
          exact go (decl.params.zip args).toList [] onlyHostedRuntime_nil hFold
        have hAssign : onlyHostedRuntime
            (decl.params.toList.reverse.map fun p => Instruction.localSet p.fvarId) := by
          generalize decl.params.toList.reverse = ps
          induction ps with
          | nil => exact onlyHostedRuntime_nil
          | cons _ _ ih => simpa [onlyHostedRuntime] using ih
        exact onlyHostedRuntime_append (onlyHostedRuntime_append hArgs hAssign)
          (by simp [onlyHostedRuntime])

private theorem compileFixedClosureFields_onlyHostedRuntime
    (closureId : FVarId) (target : LCNF.Decl .impure)
    (arity fixed : Nat) (kinds : Array AbiKind) :
    onlyHostedRuntime
      (Fir.Wasm.compileFixedClosureFields closureId target arity fixed kinds) := by
  unfold Fir.Wasm.compileFixedClosureFields
  apply onlyHostedRuntime_flatMap
  intro idx _
  unfold Fir.Wasm.compileFixedClosureField
  cases kinds[idx]? with
  | none => exact onlyHostedRuntime_nil
  | some k =>
      cases k <;> simp [onlyHostedRuntime, HostedEmittedRuntimeOp]

private theorem closureCandidateAt_onlyHostedRuntime
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {paramKinds : Array AbiKind} {fixed : Nat}
    {c : List Instruction × List Instruction}
    (hArgs : onlyHostedRuntime argumentCode)
    (hAt : Fir.Wasm.compileClosureCandidateAt declId closureId resultKind argumentCode
      argumentKinds target paramKinds fixed = some c) :
    onlyHostedRuntime c.1 ∧ onlyHostedRuntime c.2 := by
  dsimp only [Fir.Wasm.compileClosureCandidateAt] at hAt
  split at hAt
  · simp at hAt
  · split at hAt
    · simp at hAt
    · split at hAt
      · split at hAt
        · simp at hAt
        · simp only [Option.some.injEq] at hAt
          subst c
          refine ⟨by simp [onlyHostedRuntime, HostedEmittedRuntimeOp], ?_⟩
          apply onlyHostedRuntime_append
          · exact onlyHostedRuntime_append
              (compileFixedClosureFields_onlyHostedRuntime ..) hArgs
          · simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
      · cases heff : Fir.Wasm.effectiveDeclarationResultKind? target with
        | none => simp [heff] at hAt
        | some targetResult =>
            simp only [heff, Bind.bind, Option.bind] at hAt
            split at hAt
            · simp at hAt
            · simp only [Option.some.injEq] at hAt
              subst c
              refine ⟨by simp [onlyHostedRuntime, HostedEmittedRuntimeOp], ?_⟩
              apply onlyHostedRuntime_append
              · exact onlyHostedRuntime_append
                  (compileFixedClosureFields_onlyHostedRuntime ..) hArgs
              · simp [onlyHostedRuntime]

private theorem closureChainFrom_onlyHostedRuntime {final : List Instruction}
    (hFinal : onlyHostedRuntime final) (cands : List (List Instruction × List Instruction))
    (hC : ∀ c ∈ cands, onlyHostedRuntime c.1 ∧ onlyHostedRuntime c.2) :
    onlyHostedRuntime (Fir.Wasm.compileClosureCandidateChainFrom final cands) := by
  induction cands with
  | nil => exact hFinal
  | cons c rest ih =>
      have hc := hC c (by simp)
      have hr := ih fun x hx => hC x (by simp [hx])
      simp only [Fir.Wasm.compileClosureCandidateChainFrom, List.foldr_cons]
      exact onlyHostedRuntime_append hc.1
        (by simpa [Fir.Wasm.compileClosureCandidateChainFrom, onlyHostedRuntime, hc.2] using hr)

private theorem closureFallback_onlyHostedRuntime
    (ctx : Fir.Wasm.Context) (declId closureId : FVarId) (resultKind : AbiKind)
    {argumentCode : List Instruction} (argumentKinds : Array AbiKind)
    (hArgs : onlyHostedRuntime argumentCode) :
    onlyHostedRuntime (Fir.Wasm.compileClosureFallback ctx declId closureId resultKind
      argumentCode argumentKinds) := by
  unfold Fir.Wasm.compileClosureFallback
  split
  · refine onlyHostedRuntime_append (onlyHostedRuntime_append (by simp [onlyHostedRuntime]) ?_)
      (by simp [onlyHostedRuntime])
    generalize argumentKinds.toList = kinds
    clear * - hArgs
    induction argumentCode generalizing kinds with
    | nil => exact onlyHostedRuntime_nil
    | cons i rest ih =>
        cases kinds with
        | nil => exact onlyHostedRuntime_nil
        | cons kind kinds =>
            obtain ⟨hHead, hRest⟩ := onlyHostedRuntime_cons.mp hArgs
            refine onlyHostedRuntime_cons.mpr ⟨?_, ih hRest kinds⟩
            dsimp only
            split
            · simp [onlyHostedRuntime]
            · exact hHead
  · simp [onlyHostedRuntime]

private theorem compileClosureDispatch_onlyHostedRuntime
    (ctx : Fir.Wasm.Context) (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (hArgs : onlyHostedRuntime argumentCode) :
    onlyHostedRuntime
      (Fir.Wasm.compileClosureDispatch ctx declId closureId resultKind
        argumentCode argumentKinds) := by
  unfold Fir.Wasm.compileClosureDispatch
  refine onlyHostedRuntime_append (closureChainFrom_onlyHostedRuntime
    (closureFallback_onlyHostedRuntime ctx declId closureId resultKind argumentKinds hArgs) _ ?_)
    (by simp [onlyHostedRuntime])
  intro c hc
  obtain ⟨target, _, hcTarget⟩ := List.mem_flatMap.mp hc
  unfold Fir.Wasm.compileClosureCandidatesForTarget at hcTarget
  split at hcTarget
  · simp at hcTarget
  · split at hcTarget
    · simp at hcTarget
    · obtain ⟨fixed, _, hAt⟩ := List.mem_filterMap.mp hcTarget
      exact closureCandidateAt_onlyHostedRuntime hArgs hAt

private theorem applyFunction_onlyHostedRuntime (program : ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    onlyHostedRuntime (applyFunction program targets n).body := by
  refine onlyHostedRuntime_append ?_ (by simp [onlyHostedRuntime])
  rw [compileClosureCandidateChain_eq]
  refine closureChainFrom_onlyHostedRuntime (by simp [onlyHostedRuntime]) _ ?_
  intro c hc
  obtain ⟨target, _, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · simp at hc
  obtain ⟨fixed, _, hAt⟩ := List.mem_filterMap.mp hc
  unfold applyCandidateAt at hAt
  dsimp only at hAt
  obtain ⟨args, hPassed, hAt⟩ := Option.bind_eq_some_iff.mp hAt
  have hArgs : onlyHostedRuntime args.1 := by
    have hAll := applyArguments_mem hPassed
    generalize args.1 = code at hAll
    induction code with
    | nil => exact onlyHostedRuntime_nil
    | cons i rest ih =>
      refine onlyHostedRuntime_cons.mpr ⟨?_, ih fun j hj => hAll j (List.mem_cons_of_mem _ hj)⟩
      rcases hAll i (by simp) with rfl | ⟨_, rfl⟩ <;> simp [onlyHostedRuntime]
  have hExcess : ∀ taken, onlyHostedRuntime (applyExcess n taken) := by
    intro taken
    refine onlyHostedRuntime_append (onlyHostedRuntime_append (by simp [onlyHostedRuntime]) ?_)
      (by simp [onlyHostedRuntime])
    generalize List.range _ = l
    induction l with
    | nil => exact onlyHostedRuntime_nil
    | cons _ _ ih => exact onlyHostedRuntime_cons.mpr ⟨by simp [onlyHostedRuntime], ih⟩
  split at hAt
  · obtain ⟨row, hOne, hAt⟩ := Option.bind_eq_some_iff.mp hAt
    obtain ⟨hMatcher, hBody⟩ := closureCandidateAt_onlyHostedRuntime hArgs hOne
    have hBody : onlyHostedRuntime (row.2 ++ [.i32Const .tobject 0, .localSet applyResultId]) :=
      onlyHostedRuntime_append hBody (by simp [onlyHostedRuntime])
    split at hAt
    · cases hAt; exact ⟨hMatcher, onlyHostedRuntime_append hBody (hExcess _)⟩
    · cases hAt; exact ⟨hMatcher, hBody⟩
  · obtain ⟨row, hOne, hAt⟩ := Option.bind_eq_some_iff.mp hAt
    obtain ⟨hMatcher, hBody⟩ := closureCandidateAt_onlyHostedRuntime hArgs hOne
    split at hAt
    · cases hAt; exact ⟨hMatcher, onlyHostedRuntime_append hBody (hExcess _)⟩
    · cases hAt; exact ⟨hMatcher, hBody⟩

private theorem caseTagTest_onlyHostedRuntime
    (mode : CaseDiscriminatorMode) (discr : FVarId) (info : LCNF.CtorInfo) :
    onlyHostedRuntime (Fir.Wasm.caseTagTest mode discr info) := by
  cases mode <;> simp [Fir.Wasm.caseTagTest, onlyHostedRuntime, HostedEmittedRuntimeOp]

/-! ## 5. Checked LCNF compilation only emits `HostedEmittedRuntimeOp` -/

private theorem compileLetValue_onlyHostedRuntime
    {g : Spec.Check.Context} {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure} {t : ImpureType}
    {instrs : List Instruction}
    (ht : ImpureType.ofExpr? decl.type = some t)
    (hCheck : Spec.Check.letDecl g t decl.value = .ok ())
    (hComp : Fir.Wasm.compileLetValue ctx decl = .ok instrs) :
    onlyHostedRuntime instrs := by
  unfold Fir.Wasm.compileLetValue at hComp
  cases hk : Fir.Wasm.letValueKind decl with
  | error _ => simp [hk, Bind.bind, Except.bind] at hComp
  | ok resultKind =>
      simp only [hk, Bind.bind, Except.bind] at hComp
      cases hval : decl.value with
      | lit literal =>
          simp only [hval] at hComp
          cases hacc : resultKind.acceptsLiteral literal with
          | false => simp [hacc, throw, throwThe] at hComp
          | true =>
              simp only [hacc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hComp
              subst instrs
              cases literal <;> simp [Fir.Wasm.compileLiteral, onlyHostedRuntime,
                HostedEmittedRuntimeOp]
      | erased =>
          simp [hval, pure, Except.pure] at hComp
          subst instrs; simp [onlyHostedRuntime]
      | proj _ _ _ hImp => nomatch hImp
      | const _ _ _ hImp => nomatch hImp
      | fvar fvarId args =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok fnPair =>
              obtain ⟨fnInstr, fnKind⟩ := fnPair
              simp only [hl] at hComp
              cases ha : Fir.Wasm.compileArgs ctx args with
              | error _ => simp [ha] at hComp
              | ok argsPair =>
                  obtain ⟨argInstrs, argKinds⟩ := argsPair
                  simp only [ha] at hComp
                  split at hComp
                  · simp [pure, Except.pure] at hComp
                    subst instrs
                    unfold Fir.Wasm.getLocal at hl
                    cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
                    | none => simp [hf] at hl
                    | some _ =>
                        simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                        simp [onlyHostedRuntime]
                  · simp [pure, Except.pure] at hComp
                    subst instrs
                    exact compileClosureDispatch_onlyHostedRuntime ctx decl.fvarId fvarId
                      resultKind argInstrs argKinds (compileArgs_onlyHostedRuntime ha)
      | ctor info args =>
          simp only [hval] at hComp
          cases hfit : constructorTagFitsI32 info with
          | false => simp [hfit, throw, throwThe] at hComp
          | true =>
              simp only [hfit, ↓reduceIte] at hComp
              cases ha : Fir.Wasm.compileArgs ctx args with
              | error _ => simp [ha] at hComp
              | ok argsPair =>
                  obtain ⟨argInstrs, argKinds⟩ := argsPair
                  simp [ha, pure, Except.pure] at hComp
                  subst instrs
                  exact onlyHostedRuntime_append (compileArgs_onlyHostedRuntime ha)
                    (by simp [onlyHostedRuntime, HostedEmittedRuntimeOp])
      | oproj index fvarId =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨objInstr, _⟩ := p
              simp [hl, pure, Except.pure] at hComp
              subst instrs
              unfold Fir.Wasm.getLocal at hl
              cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
              | none => simp [hf] at hl
              | some _ =>
                  simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                  simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
      | uproj index fvarId =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨objInstr, _⟩ := p
              simp only [hl] at hComp
              cases hu : (resultKind == AbiKind.usize) with
              | false => simp [hu, throw, throwThe] at hComp
              | true =>
                  simp [hu, pure, Except.pure] at hComp
                  subst instrs
                  unfold Fir.Wasm.getLocal at hl
                  cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
                  | none => simp [hf] at hl
                  | some _ =>
                      simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                      simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
      | sproj width offset fvarId =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨objInstr, _⟩ := p
              simp [hl, pure, Except.pure] at hComp
              subst instrs
              unfold Fir.Wasm.getLocal at hl
              cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
              | none => simp [hf] at hl
              | some _ =>
                  simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                  have hNotUSize : resultKind ≠ .usize := by
                    intro hEq
                    subst resultKind
                    have hAbi : Fir.Wasm.abiKind? decl.type = .ok (some .usize) :=
                      letValueKind_eq_usize_imp hk
                    have htEq : t = .scalar .usize :=
                      impureType_ofExpr?_eq_usize_of_abiKind?_usize ht hAbi
                    subst htEq
                    unfold Spec.Check.letDecl at hCheck
                    rw [hval] at hCheck
                    cases hHeap : g.heap fvarId with
                    | error _ => simp [hHeap, Bind.bind, Except.bind] at hCheck
                    | ok _ =>
                        have hNeFalse : (ImpureType.scalar ScalarType.usize !=
                            ImpureType.scalar ScalarType.usize) = false := by decide
                        simp [hHeap, hNeFalse, Spec.Check.requireThat,
                          Bind.bind, Except.bind] at hCheck
                  simp [onlyHostedRuntime, HostedEmittedRuntimeOp, hNotUSize]
      | fap name args =>
          simp only [hval] at hComp
          cases hfind : ctx.program.findDecl? name with
          | none => simp [hfind, throw, throwThe] at hComp
          | some target =>
              simp only [hfind] at hComp
              split at hComp
              · cases heff : Fir.Wasm.effectiveDeclarationResultKind? target with
                | none => simp [heff, throw, throwThe] at hComp
                | some trk =>
                    simp only [heff] at hComp
                    cases hidx : ctx.cachedDeclarations.findIdx? (· == name) with
                    | none => simp [hidx, throw, throwThe] at hComp
                    | some cidx =>
                        simp [hidx, pure, Except.pure] at hComp
                        subst instrs
                        simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
              · cases ha : Fir.Wasm.compileDeclarationArguments ctx target args with
                | error _ => simp [ha] at hComp
                | ok p =>
                    obtain ⟨argInstrs, _⟩ := p
                    simp [ha, pure, Except.pure] at hComp
                    subst instrs
                    exact onlyHostedRuntime_append
                      (compileDeclarationArguments_onlyHostedRuntime ha)
                      (by simp [onlyHostedRuntime])
      | pap name args =>
          simp only [hval] at hComp
          cases hfind : ctx.program.findDecl? name with
          | none => simp [hfind, throw, throwThe] at hComp
          | some target =>
              simp only [hfind] at hComp
              split at hComp
              · simp [throw, throwThe] at hComp
              · cases ha : Fir.Wasm.compilePartialArguments ctx target args with
                | error _ => simp [ha] at hComp
                | ok p =>
                    obtain ⟨argInstrs, _⟩ := p
                    simp [ha, pure, Except.pure] at hComp
                    subst instrs
                    exact onlyHostedRuntime_append
                      (compilePartialArguments_onlyHostedRuntime ha)
                      (by simp [onlyHostedRuntime, HostedEmittedRuntimeOp])
      | reset count fvarId =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨objInstr, _⟩ := p
              simp [hl, pure, Except.pure] at hComp
              subst instrs
              unfold Fir.Wasm.getLocal at hl
              cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
              | none => simp [hf] at hl
              | some _ =>
                  simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                  simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
      | reuse fvarId info updateHeader args =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨tokInstr, _⟩ := p
              simp only [hl] at hComp
              cases ha : Fir.Wasm.compileArgs ctx args with
              | error _ => simp [ha] at hComp
              | ok argsPair =>
                  obtain ⟨argInstrs, _⟩ := argsPair
                  simp [ha, pure, Except.pure] at hComp
                  subst instrs
                  unfold Fir.Wasm.getLocal at hl
                  cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
                  | none => simp [hf] at hl
                  | some _ =>
                      simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                      simpa [onlyHostedRuntime] using
                        onlyHostedRuntime_append (compileArgs_onlyHostedRuntime ha)
                          (by simp [onlyHostedRuntime, HostedEmittedRuntimeOp])
      | box type fvarId =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨scInstr, _⟩ := p
              simp only [hl] at hComp
              cases ha : Fir.Wasm.checkedAbiKind type with
              | error _ => simp [ha] at hComp
              | ok _ =>
                  simp only [ha] at hComp
                  split at hComp
                  · simp [throw, throwThe] at hComp
                  · simp [pure, Except.pure] at hComp
                    subst instrs
                    unfold Fir.Wasm.getLocal at hl
                    cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
                    | none => simp [hf] at hl
                    | some _ =>
                        simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                        simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
      | unbox fvarId =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨objInstr, _⟩ := p
              simp [hl, pure, Except.pure] at hComp
              subst instrs
              unfold Fir.Wasm.getLocal at hl
              cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
              | none => simp [hf] at hl
              | some _ =>
                  simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                  simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
      | isShared fvarId =>
          simp only [hval] at hComp
          cases hl : Fir.Wasm.getLocal ctx fvarId with
          | error _ => simp [hl] at hComp
          | ok p =>
              obtain ⟨objInstr, _⟩ := p
              simp only [hl] at hComp
              cases hu : (resultKind == AbiKind.uint8) with
              | false => simp [hu, throw, throwThe] at hComp
              | true =>
                  simp [hu, pure, Except.pure] at hComp
                  subst instrs
                  unfold Fir.Wasm.getLocal at hl
                  cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
                  | none => simp [hf] at hl
                  | some _ =>
                      simp [hf] at hl; rcases hl with ⟨rfl, _⟩
                      simp [onlyHostedRuntime, HostedEmittedRuntimeOp]

/-- Checked `let` of source type `.scalar .usize` always produces `.scalar .usize`
(never `.object` or `.tagged`). -/
private theorem check_produced_usize
    {g : Spec.Check.Context} {v : LCNF.LetValue .impure}
    (hLet : Spec.Check.letDecl g (.scalar .usize) v = .ok ()) :
    Spec.Check.produced g.arch v (.scalar .usize) = .scalar .usize := by
  have hNoTagged : Spec.Check.fits .tagged (.scalar .usize) = false := by decide
  have hNoObject : Spec.Check.fits .object (.scalar .usize) = false := by decide
  cases v with
  | lit l =>
      cases l with
      | nat n =>
          unfold Spec.Check.letDecl at hLet
          dsimp only at hLet
          by_cases hle : n ≤ g.arch.maxTaggedPayload
          · simp [hle, hNoTagged, Spec.Check.requireThat] at hLet
          · simp [hle, hNoObject, Spec.Check.requireThat] at hLet
      | _ => rfl
  | box e x =>
      unfold Spec.Check.letDecl at hLet
      obtain ⟨t, _, hRest⟩ := except_bind_ok hLet
      cases t with
      | scalar st =>
          obtain ⟨tx, _, hRest⟩ := except_bind_ok hRest
          obtain ⟨_, _, hRest⟩ := except_bind_ok hRest
          by_cases hb : st.boxIsTagged g.arch = true
          · simp [hb, hNoTagged, Spec.Check.requireThat] at hRest
          · simp [hb, hNoObject, Spec.Check.requireThat] at hRest
      | _ => simp [throw, throwThe] at hRest
  | ctor info xs =>
      unfold Spec.Check.letDecl at hLet
      obtain ⟨_, _, hRest⟩ := except_bind_ok hLet
      obtain ⟨_, _, hRest⟩ := except_bind_ok hRest
      unfold ImpureType.ofCtor at hRest
      split at hRest <;>
        simp [hNoTagged, hNoObject, Spec.Check.requireThat] at hRest
  | pap f xs =>
      unfold Spec.Check.letDecl at hLet
      cases hf : g.program.findDecl? f with
      | none => simp [hf, throw, throwThe] at hLet
      | some d =>
          simp only [hf] at hLet
          obtain ⟨_, _, hRest⟩ := except_bind_ok hLet
          obtain ⟨_, _, hRest⟩ := except_bind_ok hRest
          simp [hNoObject, Spec.Check.requireThat] at hRest
  | _ => rfl

/-- Local-kind invariant preserved along `Spec.Check.code`: every variable in
`g.vars` whose compiled local kind is `.usize` has checked type `.scalar .usize`,
and no reset-join token owner has compiled local kind `.usize`. -/
private def USizeLocalSound (localKinds : LocalKinds) (g : Spec.Check.Context) : Prop :=
  (∀ y t, g.vars.lookup y = some t →
    Fir.Wasm.findLocalKind? localKinds y = some .usize → t = .scalar .usize) ∧
  (∀ b owner, g.tokens.lookup b = some owner →
    Fir.Wasm.findLocalKind? localKinds owner ≠ some .usize)

private theorem uSizeLocalSound_branch
    {localKinds : LocalKinds} {g : Spec.Check.Context}
    (hSound : USizeLocalSound localKinds g)
    (x : FVarId) (idx : Nat) (isRef : Bool) :
    USizeLocalSound localKinds (g.branch x idx isRef) := by
  unfold Spec.Check.Context.branch
  let v1 := if g.vars.lookup x == some .tobject && isRef then (x, ImpureType.object) :: g.vars
    else g.vars
  have h1 : ∀ y t, v1.lookup y = some t →
      Fir.Wasm.findLocalKind? localKinds y = some .usize → t = .scalar .usize := by
    intro y t hLook hKind
    dsimp only [v1] at hLook
    cases hgx : g.vars.lookup x with
    | none =>
        simp [hgx] at hLook
        exact hSound.1 y t hLook hKind
    | some tx =>
        by_cases hTob : tx = .tobject
        · subst hTob
          cases isRef with
          | false =>
              simp [hgx] at hLook
              exact hSound.1 y t hLook hKind
          | true =>
              have hSelf : (some ImpureType.tobject == some ImpureType.tobject) = true := by decide
              simp only [hgx, hSelf, Bool.and_self, ↓reduceIte] at hLook
              by_cases hEq : y = x
              · subst hEq
                have := hSound.1 y .tobject hgx hKind
                cases this
              · rw [lookup_fvar_cons_ne hEq] at hLook
                exact hSound.1 y t hLook hKind
        · have hNe := option_impureType_beq_tobject_of_ne hTob
          simp [hgx, hNe] at hLook
          exact hSound.1 y t hLook hKind
  refine ⟨fun y t hLook hKind => ?_, hSound.2⟩
  change (match g.tokens.lookup x, idx with
    | some owner, 0 => (owner, ImpureType.object) :: v1
    | _, _ => v1).lookup y = some t at hLook
  cases hTok : g.tokens.lookup x with
  | none =>
      simp only [hTok] at hLook
      exact h1 y t hLook hKind
  | some owner =>
      cases idx with
      | zero =>
          simp only [hTok] at hLook
          by_cases hEq : y = owner
          · subst hEq
            exact False.elim (hSound.2 x y hTok hKind)
          · rw [lookup_fvar_cons_ne hEq] at hLook
            exact h1 y t hLook hKind
      | succ _ =>
          simp only [hTok] at hLook
          exact h1 y t hLook hKind

private theorem uSizeLocalSound_addParams
    {localKinds : LocalKinds} {g body : Spec.Check.Context}
    {ps : Array (LCNF.Param .impure)}
    (hSound : USizeLocalSound localKinds g)
    (hResp : ∀ p ∈ ps.toList,
      Fir.Wasm.findLocalKind? localKinds p.fvarId = some .usize →
      Fir.Wasm.abiKind? p.type = .ok (some .usize))
    (hAdd : g.addParams ps = .ok body) :
    USizeLocalSound localKinds body := by
  unfold Spec.Check.Context.addParams at hAdd
  obtain ⟨vars, hFold, hRet⟩ := except_bind_ok hAdd
  simp only [pure, Except.pure, Except.ok.injEq] at hRet
  subst body
  rw [← Array.foldlM_toList] at hFold
  have go : ∀ (params : List (LCNF.Param .impure)) (vs : List (FVarId × ImpureType))
      (out : List (FVarId × ImpureType)),
      (∀ p ∈ params,
        Fir.Wasm.findLocalKind? localKinds p.fvarId = some .usize →
        Fir.Wasm.abiKind? p.type = .ok (some .usize)) →
      (∀ y t, vs.lookup y = some t →
        Fir.Wasm.findLocalKind? localKinds y = some .usize → t = .scalar .usize) →
      params.foldlM (fun acc p => do
        return (p.fvarId, ← Spec.Check.classify p.type) :: acc) vs = .ok out →
      ∀ y t, out.lookup y = some t →
        Fir.Wasm.findLocalKind? localKinds y = some .usize → t = .scalar .usize := by
    intro params
    induction params with
    | nil =>
        intro vs out _ hVs hF
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
        subst out; exact hVs
    | cons p rest ih =>
        intro vs out hP hVs hF
        rw [List.foldlM_cons] at hF
        obtain ⟨next, hStep, hTail⟩ := except_bind_ok hF
        obtain ⟨tp, hCl, hStepRet⟩ := except_bind_ok hStep
        simp only [pure, Except.pure, Except.ok.injEq] at hStepRet
        subst next
        have hc : ImpureType.ofExpr? p.type = some tp := by
          unfold Spec.Check.classify at hCl
          cases h : ImpureType.ofExpr? p.type with
          | none => simp [h] at hCl
          | some v => simp [h] at hCl; subst v; rfl
        apply ih ((p.fvarId, tp) :: vs) out
          (fun q hq => hP q (by simp [hq]))
          (fun y t hLook hKind => by
            by_cases hEq : y = p.fvarId
            · subst hEq
              rw [lookup_fvar_cons_self] at hLook
              cases hLook
              exact impureType_ofExpr?_eq_usize_of_abiKind?_usize hc
                (hP p (by simp) hKind)
            · rw [lookup_fvar_cons_ne hEq] at hLook
              exact hVs y t hLook hKind)
          hTail
  exact ⟨go ps.toList g.vars vars hResp hSound.1 hFold, hSound.2⟩

private theorem compileCodeCore_onlyHostedRuntime
    (ctx : Fir.Wasm.Context) (code : LCNF.Code .impure)
    (g : Spec.Check.Context) (instrs : List Instruction)
    (hSound : USizeLocalSound ctx.localKinds g)
    (hBinders : BindersRespectUSize
      (fun n => Fir.Wasm.findLocalKind? ctx.localKinds ⟨n⟩ = some .usize) code)
    (hCheck : Spec.Check.code g code = .ok ())
    (hComp : Fir.Wasm.compileCodeCore ctx code = some (.ok instrs)) :
    onlyHostedRuntime instrs := by
  rw [Fir.Wasm.compileCodeCore.eq_def] at hComp
  cases code with
  | «let» d k =>
      obtain ⟨valInstrs, hvLift, hComp⟩ := compileM_bind_ok hComp
      have hv := compileM_lift_ok hvLift
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold Spec.Check.code at hCheck
      obtain ⟨td, hCl, hCheck⟩ := except_bind_ok hCheck
      have ht : ImpureType.ofExpr? d.type = some td := by
        unfold Spec.Check.classify at hCl
        cases h : ImpureType.ofExpr? d.type with
        | none => simp [h] at hCl
        | some v => simp [h] at hCl; subst v; rfl
      obtain ⟨_, hLet, hCheck⟩ := except_bind_ok hCheck
      unfold BindersRespectUSize at hBinders
      have hValGood := compileLetValue_onlyHostedRuntime ht hLet hv
      have hNextSound : USizeLocalSound ctx.localKinds
          { g with
            vars := (d.fvarId, Spec.Check.produced g.arch d.value td) ::
              (match d.value with
               | .oproj _ x | .uproj _ x | .sproj _ _ x =>
                   (x, ImpureType.object) :: g.vars
               | _ => g.vars)
            tested := match d.value with
              | .isShared x => (d.fvarId, x) :: g.tested
              | _ => g.tested
            persistent := if d.value.isPersistent then
                d.fvarId :: g.persistent else g.persistent } := by
        have hMid : ∀ y t,
            (match d.value with
             | .oproj _ x | .uproj _ x | .sproj _ _ x =>
                 (x, ImpureType.object) :: g.vars
             | _ => g.vars).lookup y = some t →
            Fir.Wasm.findLocalKind? ctx.localKinds y = some .usize →
            t = .scalar .usize := by
          intro y t hLook hKind
          have hHeapNotUSize : ∀ x, g.heap x = .ok () →
              Fir.Wasm.findLocalKind? ctx.localKinds x ≠ some .usize := by
            intro x hHeap hxU
            unfold Spec.Check.Context.heap at hHeap
            obtain ⟨tx, hGet, hReq⟩ := except_bind_ok hHeap
            have hgx : g.vars.lookup x = some tx := by
              unfold Spec.Check.Context.get at hGet
              cases h : g.vars.lookup x with
              | none => simp [h] at hGet
              | some v => simp [h] at hGet; subst v; rfl
            have htxEq := hSound.1 x tx hgx hxU
            subst htxEq
            have hNotHeap : Spec.Check.mayHeap (.scalar .usize) = false := by decide
            simp [hNotHeap, Spec.Check.requireThat] at hReq
          cases hdv : d.value with
          | oproj _ x =>
              rw [hdv] at hLet
              simp only [hdv] at hLook
              have hHeap : g.heap x = .ok () := by
                unfold Spec.Check.letDecl at hLet
                obtain ⟨u, hh, _⟩ := except_bind_ok hLet
                cases u; exact hh
              by_cases hEqY : y = x
              · subst hEqY
                exact False.elim (hHeapNotUSize y hHeap hKind)
              · rw [lookup_fvar_cons_ne hEqY] at hLook
                exact hSound.1 y t hLook hKind
          | uproj _ x =>
              rw [hdv] at hLet
              simp only [hdv] at hLook
              have hHeap : g.heap x = .ok () := by
                unfold Spec.Check.letDecl at hLet
                obtain ⟨u, hh, _⟩ := except_bind_ok hLet
                cases u; exact hh
              by_cases hEqY : y = x
              · subst hEqY
                exact False.elim (hHeapNotUSize y hHeap hKind)
              · rw [lookup_fvar_cons_ne hEqY] at hLook
                exact hSound.1 y t hLook hKind
          | sproj _ _ x =>
              rw [hdv] at hLet
              simp only [hdv] at hLook
              have hHeap : g.heap x = .ok () := by
                unfold Spec.Check.letDecl at hLet
                obtain ⟨u, hh, _⟩ := except_bind_ok hLet
                cases u; exact hh
              by_cases hEqY : y = x
              · subst hEqY
                exact False.elim (hHeapNotUSize y hHeap hKind)
              · rw [lookup_fvar_cons_ne hEqY] at hLook
                exact hSound.1 y t hLook hKind
          | _ =>
              simp only [hdv] at hLook
              exact hSound.1 y t hLook hKind
        refine ⟨fun y t hLook hKind => ?_, hSound.2⟩
        by_cases hEqY : y = d.fvarId
        · subst hEqY
          rw [lookup_fvar_cons_self] at hLook
          cases hLook
          have hAbi : Fir.Wasm.abiKind? d.type = .ok (some .usize) :=
            hBinders.1 (by rw [findLocalKind?_mk_name]; exact hKind)
          have htd : td = .scalar .usize :=
            impureType_ofExpr?_eq_usize_of_abiKind?_usize ht hAbi
          subst htd
          exact check_produced_usize hLet
        · rw [lookup_fvar_cons_ne hEqY] at hLook
          exact hMid y t hLook hKind
      have hRestGood := compileCodeCore_onlyHostedRuntime ctx k _ restInstrs
        hNextSound hBinders.2 hCheck hk
      exact onlyHostedRuntime_append
        (onlyHostedRuntime_append hValGood (by simp [onlyHostedRuntime]))
        hRestGood
  | «fun» _ _ hImp => nomatch hImp
  | jp d k =>
      let ctx' : Fir.Wasm.Context := { ctx with joins := (d.fvarId, d) :: ctx.joins }
      obtain ⟨entryInstrs, he, hComp⟩ := compileM_bind_ok hComp
      obtain ⟨bodyInstrs, hb, hComp⟩ := compileM_bind_ok hComp
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold BindersRespectUSize at hBinders
      unfold Spec.Check.code at hCheck
      obtain ⟨dt, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨bodyCtx, hAdd, hCheck⟩ := except_bind_ok hCheck
      have hBodySound : USizeLocalSound ctx'.localKinds bodyCtx :=
        uSizeLocalSound_addParams hSound
          (fun p hp hk => hBinders.1 p hp (by rw [findLocalKind?_mk_name]; exact hk))
          hAdd
      have hJpLt : sizeOf d.value < sizeOf (LCNF.Code.jp d k) :=
        code_jp_value_sizeOf_lt d k
      have hBodyAndK : onlyHostedRuntime bodyInstrs ∧ onlyHostedRuntime entryInstrs := by
        dsimp only at hCheck
        cases hbc : Spec.Check.code bodyCtx d.value with
        | ok u =>
            cases u
            simp only [hbc, Bind.bind, Except.bind, pure, Except.pure] at hCheck
            refine ⟨compileCodeCore_onlyHostedRuntime ctx' d.value bodyCtx bodyInstrs
              hBodySound hBinders.2.1 hbc hb, ?_⟩
            exact compileCodeCore_onlyHostedRuntime ctx' k
              { g with joins := (d.fvarId, d.params, false) :: g.joins }
              entryInstrs hSound hBinders.2.2 hCheck he
        | error first =>
            simp only [hbc] at hCheck
            cases hReset : Spec.Check.resetParams d.params with
            | false => simp [hReset, throw, throwThe, Bind.bind, Except.bind] at hCheck
            | true =>
                simp only [hReset, ↓reduceIte, Bind.bind, Except.bind] at hCheck
                cases hps : d.params.toList with
                | nil => simp [hps, throw, throwThe] at hCheck
                | cons px rest1 =>
                    cases rest1 with
                    | nil => simp [hps, throw, throwThe] at hCheck
                    | cons pb rest2 =>
                        cases rest2 with
                        | cons _ _ => simp [hps, throw, throwThe] at hCheck
                        | nil =>
                            simp only [hps] at hCheck
                            let refined : Spec.Check.Context :=
                              { bodyCtx with
                                tokens := (pb.fvarId, px.fvarId) :: bodyCtx.tokens }
                            cases hrc : Spec.Check.code refined d.value with
                            | error _ => simp [refined, hrc, throw, throwThe] at hCheck
                            | ok u =>
                                cases u
                                simp only [refined, hrc, pure, Except.pure] at hCheck
                                have hpxNotUSize :
                                    Fir.Wasm.findLocalKind? ctx'.localKinds px.fvarId ≠
                                      some .usize := by
                                  intro hU
                                  have hAbi := hBinders.1 px
                                    (by rw [hps]; simp)
                                    (by rw [findLocalKind?_mk_name]; exact hU)
                                  have hTob : ImpureType.ofExpr? px.type = some .tobject := by
                                    unfold Spec.Check.resetParams at hReset
                                    rw [hps] at hReset
                                    cases hPx : ImpureType.ofExpr? px.type with
                                    | none => simp [hPx] at hReset
                                    | some t0 =>
                                        simp only [hPx, Bool.and_eq_true] at hReset
                                        rw [option_impureType_beq_tobject_eq_true_iff.mp hReset.1]
                                  have hEqT :=
                                    impureType_ofExpr?_eq_usize_of_abiKind?_usize hTob hAbi
                                  cases hEqT
                                have hRefSound : USizeLocalSound ctx'.localKinds refined := by
                                  refine ⟨hBodySound.1, fun b owner hLook => ?_⟩
                                  dsimp only [refined] at hLook
                                  by_cases hEqB : b = pb.fvarId
                                  · subst hEqB
                                    rw [lookup_fvar_cons_self] at hLook
                                    cases hLook
                                    exact hpxNotUSize
                                  · rw [lookup_fvar_cons_ne hEqB] at hLook
                                    exact hBodySound.2 b owner hLook
                                refine ⟨compileCodeCore_onlyHostedRuntime ctx' d.value refined
                                  bodyInstrs hRefSound hBinders.2.1 hrc hb, ?_⟩
                                exact compileCodeCore_onlyHostedRuntime ctx' k
                                  { g with joins := (d.fvarId, d.params, true) :: g.joins }
                                  entryInstrs hSound hBinders.2.2 hCheck he
      simpa [onlyHostedRuntime] using ⟨hBodyAndK.2, hBodyAndK.1⟩
  | jmp fvarId args =>
      exact compileJump_onlyHostedRuntime (compileM_lift_ok hComp)
  | cases cs =>
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      unfold BindersRespectUSize at hBinders
      rw [bindersRespectUSizeAlts_iff] at hBinders
      have hAltChecked : ∀ (alts : List (LCNF.Alt .impure)) (fb : Option Nat),
          Spec.Check.alternatives g cs.discr fb alts = .ok () →
          ∀ alt ∈ alts, ∃ g', USizeLocalSound ctx.localKinds g' ∧
            Spec.Check.code g' alt.getCode = .ok () := by
        intro alts
        induction alts with
        | nil => intro _ _ _ h0; cases h0
        | cons a rest ih =>
            intro fb hAlts alt hMem
            cases a with
            | ctorAlt info body =>
                unfold Spec.Check.alternatives at hAlts
                obtain ⟨_, hb, hTail⟩ := except_bind_ok hAlts
                rcases List.mem_cons.mp hMem with rfl | hRest
                · exact ⟨g.branch cs.discr info.cidx info.isRef,
                    uSizeLocalSound_branch hSound cs.discr info.cidx info.isRef, hb⟩
                · exact ih _ hTail alt hRest
            | default body =>
                unfold Spec.Check.alternatives at hAlts
                obtain ⟨u, hb, hTail⟩ := except_bind_ok hAlts
                cases u
                rcases List.mem_cons.mp hMem with rfl | hRest
                · cases fb with
                  | none => exact ⟨g, hSound, hb⟩
                  | some n => exact ⟨g.branch cs.discr n false,
                      uSizeLocalSound_branch hSound cs.discr n false, hb⟩
                · exact ih _ hTail alt hRest
            | alt _ _ _ hImp => nomatch hImp
      have hAltGood : ∀ alt ∈ cs.alts.toList, ∀ out,
          Fir.Wasm.compileCodeCore ctx alt.getCode = some (.ok out) →
          onlyHostedRuntime out := by
        intro alt hAltMem out hOut
        have hAltLt : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cs) := by
          have h1 : sizeOf alt.getCode < sizeOf cs.alts.toList := by
            have hlt := List.sizeOf_lt_of_mem hAltMem
            cases alt with
            | ctorAlt _ _ => simp [LCNF.Alt.getCode] at hlt ⊢; omega
            | default _ => simp [LCNF.Alt.getCode] at hlt ⊢; omega
            | alt _ _ _ hImp => nomatch hImp
          exact Nat.lt_trans h1 (code_cases_alts_sizeOf_lt cs)
        obtain ⟨g', hSound', hCheck'⟩ :=
          hAltChecked cs.alts.toList none hCheck alt hAltMem
        exact compileCodeCore_onlyHostedRuntime ctx alt.getCode g' out
          hSound' (hBinders alt hAltMem) hCheck' hOut
      obtain ⟨fallback, hfb, hChain⟩ := compileM_bind_ok hComp
      have hFbGood : onlyHostedRuntime fallback := by
        unfold Fir.Wasm.compileCaseFallbackWithM at hfb
        cases hfind : cs.alts.toList.find? Fir.Wasm.isDefaultAlt with
        | none =>
            simp only [hfind] at hfb
            have hEq := compileM_pure_ok hfb
            subst fallback; simp [onlyHostedRuntime]
        | some found =>
            have hFoundMem := List.mem_of_find?_eq_some hfind
            cases found with
            | default c =>
                simp only [hfind] at hfb
                exact hAltGood (.default c) hFoundMem fallback hfb
            | ctorAlt _ _ =>
                simp only [hfind] at hfb
                have hEq := compileM_pure_ok hfb
                subst fallback; simp [onlyHostedRuntime]
            | alt _ _ _ hImp => nomatch hImp
      have hChainGood : ∀ (alts : List (LCNF.Alt .impure)) (out : List Instruction),
          (∀ alt ∈ alts, ∀ b,
            Fir.Wasm.compileCodeCore ctx alt.getCode = some (.ok b) →
            onlyHostedRuntime b) →
          Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCodeCore ctx)
            (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr alts
            fallback = some (.ok out) →
          onlyHostedRuntime out := by
        intro alts
        induction alts with
        | nil =>
            intro out _ hCh
            rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
            have hEq := compileM_pure_ok hCh
            subst out; exact hFbGood
        | cons a rest ih =>
            intro out hSub hCh
            rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
            cases a with
            | default _ =>
                exact ih out (fun x hx => hSub x (by simp [hx])) hCh
            | alt _ _ _ hImp => nomatch hImp
            | ctorAlt info body =>
                cases hfits : Fir.Wasm.caseConstructorTagFits
                    (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) info with
                | false =>
                    simp [hfits, throw, throwThe, MonadExceptOf.throw, Bind.bind,
                      ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh
                    cases hCh
                | true =>
                    simp only [hfits, ↓reduceIte] at hCh
                    obtain ⟨thenBody, htBody, hCh⟩ := compileM_bind_ok hCh
                    obtain ⟨elseBody, heBody, hCh⟩ := compileM_bind_ok hCh
                    have hEq := compileM_pure_ok hCh
                    subst out
                    have hThen := hSub (.ctorAlt info body) (by simp) thenBody htBody
                    have hElse := ih elseBody (fun x hx => hSub x (by simp [hx])) heBody
                    exact onlyHostedRuntime_append (caseTagTest_onlyHostedRuntime ..)
                      (by cases Fir.Wasm.caseDiscriminatorMode ctx cs.discr <;>
                        simp [Fir.Wasm.caseTagEq, onlyHostedRuntime, hThen, hElse])
      exact hChainGood cs.alts.toList instrs hAltGood hChain
  | «return» fvarId =>
      obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
      have hl := compileM_lift_ok hlLift
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold Fir.Wasm.getLocal at hl
      cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
      | none => simp [hf] at hl
      | some _ =>
          simp [hf] at hl; cases p; rcases hl with ⟨rfl, _⟩
          simp [onlyHostedRuntime]
  | unreach _ =>
      have hEq := compileM_pure_ok hComp
      subst instrs; simp [onlyHostedRuntime]
  | oset fvarId index arg k =>
      obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
      have hl := compileM_lift_ok hlLift
      obtain ⟨ap, haLift, hComp⟩ := compileM_bind_ok hComp
      obtain ⟨argInstrs, argKind⟩ := ap
      have ha := compileM_lift_ok haLift
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      unfold BindersRespectUSize at hBinders
      have hRest := compileCodeCore_onlyHostedRuntime ctx k g restInstrs
        hSound hBinders hCheck hk
      unfold Fir.Wasm.getLocal at hl
      cases hf : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
      | none => simp [hf] at hl
      | some _ =>
          simp [hf] at hl; cases p; rcases hl with ⟨rfl, _⟩
          have hCall : onlyHostedRuntime [.call (.runtime (.objectSet index argKind))] := by
            simp [onlyHostedRuntime, HostedEmittedRuntimeOp]
          have hBody := onlyHostedRuntime_append
            (onlyHostedRuntime_append (compileArg_onlyHostedRuntime ha) hCall)
            hRest
          rw [List.cons_append, List.cons_append]
          unfold onlyHostedRuntime
          exact hBody
  | uset fvarId index fieldId k =>
      obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
      have hl := compileM_lift_ok hlLift
      obtain ⟨fp, hfLift, hComp⟩ := compileM_bind_ok hComp
      have hf := compileM_lift_ok hfLift
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      unfold BindersRespectUSize at hBinders
      have hRest := compileCodeCore_onlyHostedRuntime ctx k g restInstrs
        hSound hBinders hCheck hk
      unfold Fir.Wasm.getLocal at hl hf
      cases hfl : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
      | none => simp [hfl] at hl
      | some _ =>
          simp [hfl] at hl; cases p; rcases hl with ⟨rfl, _⟩
          cases hff : Fir.Wasm.findLocalKind? ctx.localKinds fieldId with
          | none => simp [hff] at hf
          | some _ =>
              simp [hff] at hf; cases fp; rcases hf with ⟨rfl, _⟩
              simp [onlyHostedRuntime, HostedEmittedRuntimeOp, hRest]
  | sset fvarId width offset fieldId e k =>
      obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
      have hl := compileM_lift_ok hlLift
      obtain ⟨fp, hfLift, hComp⟩ := compileM_bind_ok hComp
      have hf := compileM_lift_ok hfLift
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨te, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨ty, hGetY, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, hr, hCheck⟩ := except_bind_ok hCheck
      have hgy : g.vars.lookup fieldId = some ty := by
        unfold Spec.Check.Context.get at hGetY
        cases h : g.vars.lookup fieldId with
        | none => simp [h] at hGetY
        | some v => simp [h] at hGetY; subst v; rfl
      unfold BindersRespectUSize at hBinders
      have hRest := compileCodeCore_onlyHostedRuntime ctx k g restInstrs
        hSound hBinders hCheck hk
      unfold Fir.Wasm.getLocal at hl hf
      cases hfl : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
      | none => simp [hfl] at hl
      | some _ =>
          simp [hfl] at hl; cases p; rcases hl with ⟨rfl, _⟩
          cases hff : Fir.Wasm.findLocalKind? ctx.localKinds fieldId with
          | none => simp [hff] at hf
          | some fk =>
              simp [hff] at hf; cases fp; rcases hf with ⟨rfl, rfl⟩
              have hNotUSize : fk ≠ .usize := by
                intro hEqFk
                subst fk
                have hty : ty = .scalar .usize := hSound.1 fieldId ty hgy hff
                subst hty
                unfold Spec.Check.requireThat at hr
                split at hr
                · rename_i hCond
                  cases te with
                  | scalar st =>
                      cases st <;> exact absurd hCond (by decide)
                  | _ => exact absurd hCond (by decide)
                · cases hr
              simp [onlyHostedRuntime, HostedEmittedRuntimeOp, hNotUSize, hRest]
  | setTag fvarId tag k =>
      obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
      have hl := compileM_lift_ok hlLift
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      unfold BindersRespectUSize at hBinders
      have hRest := compileCodeCore_onlyHostedRuntime ctx k g restInstrs
        hSound hBinders hCheck hk
      unfold Fir.Wasm.getLocal at hl
      cases hfl : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
      | none => simp [hfl] at hl
      | some _ =>
          simp [hfl] at hl; cases p; rcases hl with ⟨rfl, _⟩
          simp [onlyHostedRuntime, HostedEmittedRuntimeOp, hRest]
  | inc fvarId amount check persistent k =>
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      unfold BindersRespectUSize at hBinders
      have hRest := compileCodeCore_onlyHostedRuntime ctx k g restInstrs
        hSound hBinders hCheck hk
      cases persistent with
      | true =>
          have hEq := compileM_pure_ok hComp
          subst instrs; exact hRest
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hComp
          obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
          have hl := compileM_lift_ok hlLift
          have hEq := compileM_pure_ok hComp
          subst instrs
          unfold Fir.Wasm.getLocal at hl
          cases hfl : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
          | none => simp [hfl] at hl
          | some _ =>
              simp [hfl] at hl; cases p; rcases hl with ⟨rfl, _⟩
              simp [onlyHostedRuntime, HostedEmittedRuntimeOp, hRest]
  | dec fvarId amount check persistent fields? k =>
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      have hCheckK : Spec.Check.code g k = .ok () := by
        cases fields? with
        | none => exact hCheck
        | some m =>
            obtain ⟨_, _, hCheck'⟩ := except_bind_ok hCheck
            exact hCheck'
      unfold BindersRespectUSize at hBinders
      have hRest := compileCodeCore_onlyHostedRuntime ctx k g restInstrs
        hSound hBinders hCheckK hk
      cases persistent with
      | true =>
          have hEq := compileM_pure_ok hComp
          subst instrs; exact hRest
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hComp
          obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
          have hl := compileM_lift_ok hlLift
          have hEq := compileM_pure_ok hComp
          subst instrs
          unfold Fir.Wasm.getLocal at hl
          cases hfl : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
          | none => simp [hfl] at hl
          | some _ =>
              simp [hfl] at hl; cases p; rcases hl with ⟨rfl, _⟩
              simp [onlyHostedRuntime, HostedEmittedRuntimeOp, hRest]
  | del fvarId k =>
      obtain ⟨p, hlLift, hComp⟩ := compileM_bind_ok hComp
      have hl := compileM_lift_ok hlLift
      obtain ⟨restInstrs, hk, hComp⟩ := compileM_bind_ok hComp
      have hEq := compileM_pure_ok hComp
      subst instrs
      unfold Spec.Check.code at hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      obtain ⟨_, _, hCheck⟩ := except_bind_ok hCheck
      unfold BindersRespectUSize at hBinders
      have hRest := compileCodeCore_onlyHostedRuntime ctx k g restInstrs
        hSound hBinders hCheck hk
      unfold Fir.Wasm.getLocal at hl
      cases hfl : Fir.Wasm.findLocalKind? ctx.localKinds fvarId with
      | none => simp [hfl] at hl
      | some _ =>
          simp [hfl] at hl; cases p; rcases hl with ⟨rfl, _⟩
          simp [onlyHostedRuntime, HostedEmittedRuntimeOp, hRest]
termination_by sizeOf code
decreasing_by
  all_goals
    subst code
    first
      | exact hJpLt
      | exact hAltLt
      | simp_wf

/-! ## 6. Whole-declaration and whole-module hosted resolution theorems -/

private theorem lowerDecl_onlyHostedRuntime
    {program : ImpureProgram} {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    {decl : LCNF.Decl .impure} {fn : Fir.Wasm.Function}
    (hTyped : Spec.TypedDecl .bits32 .leanC program decl)
    (hHyg : Fir.LeanIR.ImpureHygiene.declHygienic decl = true)
    (hLower : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? decl = .ok (some fn)) :
    onlyHostedRuntime fn.body := by
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at hLower
  cases hval : decl.value with
  | extern _ => simp [hval, pure, Except.pure] at hLower
  | code body =>
      simp only [hval] at hLower
      obtain ⟨paramLocals, hParams, hLower⟩ := except_bind_ok hLower
      obtain ⟨bodyLocals, hCol, hLower⟩ := except_bind_ok hLower
      obtain ⟨refinedLocals, hRef, hLower⟩ := except_bind_ok hLower
      let ctx : Fir.Wasm.Context := {
        program
        localKinds := paramLocals.reverse ++ refinedLocals.reverse
        cachedDeclarations
        closureCandidates? }
      obtain ⟨compiledBody, hBody, hLower⟩ := except_bind_ok hLower
      have hFnBody : fn.body = compiledBody := by
        cases heff : Fir.Wasm.effectiveDeclarationResultKind? decl with
        | some _ =>
            simp [heff, Bind.bind, Except.bind, pure, Except.pure] at hLower
            subst fn; rfl
        | none =>
            cases hrk : Fir.Wasm.resultKinds decl.type with
            | error _ => simp [heff, hrk, throw, throwThe, Bind.bind, Except.bind] at hLower
            | ok _ =>
                simp [heff, hrk, Bind.bind, Except.bind, pure, Except.pure] at hLower
                subst fn; rfl
      rw [hFnBody]
      rcases hTyped with ⟨resTy, g, _, hAddG, hCheckCode⟩
      rw [hval] at hCheckCode
      have hBindsUnique :=
        Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique hHyg
      have hSplitUnique : List.Pairwise (fun a b => a.name ≠ b.name)
          (Fir.LeanIR.ImpureHygiene.paramIds decl.params ++
            Fir.LeanIR.ImpureHygiene.codeBinders body) := by
        simpa [Fir.LeanIR.ImpureHygiene.BinderNamesUnique,
          Fir.LeanIR.ImpureHygiene.declBinders, hval] using hBindsUnique
      have hParts := List.pairwise_append.mp hSplitUnique
      have hParamUnique := hParts.1
      have hBodyUnique := hParts.2.1
      have hParamBodyDisj := hParts.2.2
      have hLocalKindUSize : ∀ y : FVarId,
          Fir.Wasm.findLocalKind? ctx.localKinds y = some .usize →
          (∃ p ∈ decl.params.toList,
            p.fvarId.name = y.name ∧
              Fir.Wasm.abiKind? p.type = .ok (some .usize)) ∨
            BoundAsUSizeInCode y.name body := by
        intro y hFind
        obtain ⟨id, hIdName, hIdMem⟩ := findLocalKind?_eq_some_mem hFind
        rcases List.mem_append.mp hIdMem with hInParam | hInRef
        · have hInP : (id, AbiKind.usize) ∈ paramLocals :=
            List.mem_reverse.mp hInParam
          obtain ⟨p, hpMem, hpName, hpAbi⟩ :=
            addDeclarationParams_mem_usize hParams hInP
          exact Or.inl ⟨p, hpMem, hpName.trans hIdName, hpAbi⟩
        · have hInR : (id, AbiKind.usize) ∈ refinedLocals :=
            List.mem_reverse.mp hInRef
          unfold Fir.Wasm.refineNamedCallLocalKinds at hRef
          obtain ⟨updates, hUpd, hRefRet⟩ := except_bind_ok hRef
          simp only [pure, Except.pure, Except.ok.injEq] at hRefRet
          subst refinedLocals
          rcases applyEffectiveLocalKindUpdates_mem_imp hInR with
            hInBody | ⟨id', hId'Name, hId'Upd⟩
          · unfold Fir.Wasm.collectLocals at hCol
            obtain ⟨insertions, hIns, hColRet⟩ := except_bind_ok hCol
            simp only [pure, Except.pure, Except.ok.injEq] at hColRet
            subst bodyLocals
            rcases applyLocalKindInsertions_mem_imp hInBody with h0 | hMemIns
            · simp at h0
            · rw [← hIdName]
              exact Or.inr
                (collectLocalKindInsertions_mem_usize body insertions hIns id hMemIns)
          · rw [← hIdName, ← hId'Name]
            exact Or.inr
              (collectEffectiveLocalKindUpdates_mem_usize program body updates hUpd id' hId'Upd)
      have hParamResp : ∀ p ∈ decl.params.toList,
          Fir.Wasm.findLocalKind? ctx.localKinds p.fvarId = some .usize →
          Fir.Wasm.abiKind? p.type = .ok (some .usize) := by
        intro p hpMem hFind
        rcases hLocalKindUSize p.fvarId hFind with ⟨q, hqMem, hqName, hqAbi⟩ | hInB
        · have hSame := param_eq_of_pairwise_name decl.params.toList
            (by simpa [Fir.LeanIR.ImpureHygiene.paramIds] using hParamUnique)
            hqMem hpMem hqName
          subst hSame
          exact hqAbi
        · obtain ⟨id, hIdMem, hIdName⟩ := boundAsUSizeInCode_mem_codeBinders hInB
          exact False.elim (hParamBodyDisj p.fvarId
            (List.mem_map.mpr ⟨p, hpMem, rfl⟩) id hIdMem hIdName.symm)
      have hInitSound : USizeLocalSound ctx.localKinds g :=
        uSizeLocalSound_addParams
          ⟨fun _ _ h0 => by simp [List.lookup] at h0,
            fun _ _ h0 => by simp [List.lookup] at h0⟩
          hParamResp hAddG
      have hBindersRaw := bindersRespectUSize_of_hygiene body
        (fun n => ∃ p ∈ decl.params.toList,
          p.fvarId.name = n ∧ Fir.Wasm.abiKind? p.type = .ok (some .usize))
        (fun id hIdMem hEx => by
          obtain ⟨p, hpMem, hpName, _⟩ := hEx
          exact hParamBodyDisj p.fvarId (List.mem_map.mpr ⟨p, hpMem, rfl⟩)
            id hIdMem hpName)
        hBodyUnique
      have hBinders := bindersRespectUSize_mono
        (fun n hn => hLocalKindUSize ⟨n⟩ hn) hBindersRaw
      exact compileCodeCore_onlyHostedRuntime ctx body g compiledBody
        hInitSound hBinders hCheckCode
        (Fir.Wasm.finishCompileResult_eq_ok_iff.mp hBody)

/-- Every runtime operation emitted by `Fir.Wasm.lowerWithClosureTargetFilter`
on a typed `bits32` impure program satisfies `HostedEmittedRuntimeOp`. -/
theorem lowerWithClosureTargetFilter_runtimeOperations_hosted
    {program : ImpureProgram} {targets? : Option (Array Name)}
    {source : Fir.Wasm.Module}
    (typed : Spec.TypedImpureProgram .bits32 program)
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter program targets? = .ok source) :
    ∀ op ∈ source.runtimeOperations.toList, HostedEmittedRuntimeOp op := by
  obtain ⟨declared, _, rows, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp lowered
  have hGoodFns : ∀ fn ∈ declared ++ applyFunctions program
      ((targets?.map fun names => program.decls.filter fun target =>
        names.contains target.name).getD program.decls) declared, onlyHostedRuntime fn.body := by
    intro fn hFnMem
    rcases Array.mem_append.mp hFnMem with hFnMem | hFnMem
    · obtain ⟨d, hdMem, hLowerD⟩ := Fir.Compiler.Coverage.filterMapM_source_of_mem rows hFnMem
      have hTypedD := typed.declarations d hdMem
      have hHygD := (Array.all_eq_true_iff_forall_mem.mp typed.hygiene) d hdMem
      exact lowerDecl_onlyHostedRuntime hTypedD hHygD hLowerD
    · obtain ⟨n, rfl⟩ := mem_applyFunctions hFnMem
      exact applyFunction_onlyHostedRuntime ..
  intro op hOpMem
  exact collectRuntimeOps_hosted hGoodFns op (Array.mem_toList_iff.mp hOpMem)

/-- Every runtime operation emitted by `Fir.Wasm.lower` on a typed `bits32`
impure program satisfies `HostedEmittedRuntimeOp`. -/
theorem lower_runtimeOperations_hosted
    {program : ImpureProgram} {source : Fir.Wasm.Module}
    (typed : Spec.TypedImpureProgram .bits32 program)
    (lowered : Fir.Wasm.lower program = .ok source) :
    ∀ op ∈ source.runtimeOperations.toList, HostedEmittedRuntimeOp op :=
  lowerWithClosureTargetFilter_runtimeOperations_hosted typed lowered

/-- `CachedExport.route` preserves `runtimeOperations` across all routed names. -/
theorem route_preserves_runtimeOperations
    (module : Fir.Wasm.Module) (names : Array Name) (out : Fir.Wasm.Module)
    (routed : Fir.Wasm.Emit.CachedExport.route module names = .ok out) :
    out.runtimeOperations = module.runtimeOperations := by
  change names.foldlM routeOne module = .ok out at routed
  rw [← Array.foldlM_toList] at routed
  have go : ∀ (xs : List Name) (m o : Fir.Wasm.Module),
      xs.foldlM routeOne m = .ok o → o.runtimeOperations = m.runtimeOperations := by
    intro xs
    induction xs with
    | nil =>
        intro m o h
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
        subst o; rfl
    | cons name rest ih =>
        intro m o h
        rw [List.foldlM_cons] at h
        obtain ⟨next, hStep, hTail⟩ := except_bind_ok h
        exact (ih next o hTail).trans (routeOne_preserves_runtimeOperations m name next hStep)
  exact go names.toList module out routed

/-- Every validated symbolic module produced by `Fir.Wasm.lower` on a typed
`bits32` program resolves unconditionally in `FirTalos.Concrete.resolveHosts`. -/
theorem resolveHosts_of_lowerProgram
    {program : ImpureProgram} {source : Fir.Wasm.Module}
    (typed : Spec.TypedImpureProgram .bits32 program)
    (lowered : Fir.Wasm.lower program = .ok source)
    (validated : Fir.Wasm.validateModule source = .ok ()) :
    ∃ hosts, FirTalos.Concrete.resolveHosts source = .ok hosts :=
  resolveHosts_of_validated_emitted source validated
    (lower_runtimeOperations_hosted typed lowered)

/-- Every validated symbolic module produced by `lowerWithTailCalls` on a typed
`bits32` program resolves unconditionally. -/
theorem resolveHosts_of_lowerWithTailCalls
    {program : ImpureProgram} {lowered : Fir.Wasm.Module}
    (typed : Spec.TypedImpureProgram .bits32 program)
    (compiled : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (validated : Fir.Wasm.validateModule lowered = .ok ()) :
    ∃ hosts, FirTalos.Concrete.resolveHosts lowered = .ok hosts := by
  obtain ⟨source, hLower, _, _, _, hOps, _⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables compiled
  exact resolveHosts_of_validated_emitted lowered validated (by
    rw [hOps]
    exact lower_runtimeOperations_hosted typed hLower)

/-- Every hosted artifact produced by `FirTalos.hostedBackend.compile` on a
typed `bits32` program resolves unconditionally (both validation and runtime
host availability are discharged from compilation alone). -/
theorem resolveHosts_of_hostedCompile_typed
    {program : ImpureProgram} {entries : Array Name} {artifact : HostedArtifact}
    (typed : Spec.TypedImpureProgram .bits32 program)
    (compiled : FirTalos.hostedBackend.compile program entries = .ok artifact) :
    ∃ hosts, FirTalos.Concrete.resolveHosts artifact.symbolic = .ok hosts := by
  obtain ⟨lowered, hLowerTC, hRoute⟩ := hostedCompile_lower_and_route compiled
  obtain ⟨source, hLower, _, _, _, hOps, _⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables hLowerTC
  have hValidated := adapt_source_valid artifact.adaptedFromSource
  have hRouteOps := route_preserves_runtimeOperations lowered entries artifact.symbolic hRoute
  exact resolveHosts_of_validated_emitted artifact.symbolic hValidated (by
    rw [hRouteOps, hOps]
    exact lower_runtimeOperations_hosted typed hLower)

/-- Main Tier-1 elimination theorem: every `CompiledArtifact FirTalos.hostedBackend`
of a `checkModule .bits32`-checked module resolves unconditionally in
`FirTalos.Concrete.resolveHosts`. -/
theorem resolveHosts_of_hostedBackend_compile
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (checked : Spec.checkModule .bits32 mod = true)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) :
    ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts :=
  resolveHosts_of_hostedCompile_typed (Spec.checkModule_sound checked).typed art.compiled

/-- Direct `Contract.Accepted` corollary for `HostedGeneralSimulation`
(eliminates the extra `resolved` hypothesis from Count 2 of `docs/proof-strategy.md`). -/
theorem resolveHosts_of_hostedBackend_accepted
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (accepted : Accepted mod entry)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) :
    ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts := by
  have checked : Spec.checkModule .bits32 mod = true := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    cases h : Spec.checkModule .bits32 mod with
    | false => simp [h] at accepted
    | true => rfl
  exact resolveHosts_of_hostedBackend_compile checked art

end FirTalos.HostedCompileResolves
