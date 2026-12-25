import FirTalos.TailCallRefinementStatic
import FirTalos.GenericTargetMachine

/-!
# Execution Primitives for Wasm-to-Wasm Tail-Call Refinement

This module proves the low-level operational lemmas on
`GenericTargetMachine.targetStepWithTerminal`:
1. `SilentSteps` and `SimAdvance` composition and `atTime` advancement.
2. Multi-step execution of `wasmParamSets` (`parameterAssignments`) and
   `wasmLocalInits` (`localInitializations`).
3. Silent unwinding of compressed `TailFrameChain` call frames and inner
   structured-control frames (`return` and `br`).
4. `Wasm.execOne` agreement across `pre`/`post` modules for all non-local
   atomic instructions and imported calls, and operand stack height
   preservation under `Fir.Wasm.checkInstruction`.
-/

namespace FirTalos.TailCallRefinement

open Lean
open Fir.Wasm
open Fir.Wasm.Emit.TailCall
open Fir.Compiler
open FirTalos.Correctness
open FirTalos.GenericTargetMachine

open private
  containsFVar
  localsNeedingInitialization
  containsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall

open private
  checkUnaryPhysical
  checkBinaryPhysical
  checkLoadPhysical
  checkStorePhysical
  from Fir.Wasm.Validate

/-! ### Contracts on host functions and atomic instruction sets -/

/-- Well-formed host arity: every returning imported host function produces at
least as many physical values as its declared Wasm import result arity. -/
def HostAritySound {σ : Type} (mod : Wasm.Module) (env : Wasm.HostEnv σ) : Prop :=
  ∀ {id : Nat} {imp : Wasm.ImportDecl} {hf : Wasm.HostFn σ}
    {store : Wasm.Store σ} {args vs : List Wasm.Value} {after : Wasm.Store σ},
    mod.imports[id]? = some imp →
    env.funcs[id]? = some hf →
    hf.invoke store args = .Return vs after →
    imp.results.length ≤ vs.length

/-- The atomic predicate accepts the instructions needed to execute tail-call
restarts (`localGet`, `localSet`, and any zero-initializers emitted by
`localInitializations` for rewritten functions). -/
def RestartInstructionsAtomic (isAtomic : Wasm.Instruction → Bool)
    (m : Fir.Wasm.Module) : Prop :=
  (∀ i, isAtomic (.localGet i) = true) ∧
  (∀ i, isAtomic (.localSet i) = true) ∧
  (∀ f ∈ m.functions.toList,
    containsDirectSelfTailCall f f.body = true →
    ∀ inst ∈ wasmLocalInits f, isAtomic inst = true)

/-! ### `SilentSteps` and `SimAdvance` -/

/-- `k` deterministic steps that never alter `store` and never depend on `stepIdx`. -/
inductive SilentSteps {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)) :
    Nat → StructuredWasmState σ → StructuredWasmState σ → Prop where
  | zero (s : StructuredWasmState σ) : SilentSteps step 0 s s
  | succ {k : Nat} {s mid t : StructuredWasmState σ}
      (hStep : ∀ n, step n s = .inr mid)
      (hStore : mid.store = s.store)
      (hRest : SilentSteps step k mid t) :
      SilentSteps step (k + 1) s t

theorem SilentSteps.store_eq {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {k : Nat} {s t : StructuredWasmState σ}
    (h : SilentSteps step k s t) : t.store = s.store := by
  induction h with
  | zero _ => rfl
  | succ _ hStore _ ih => exact ih.trans hStore

theorem SilentSteps.trans {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {k₁ k₂ : Nat} {s mid t : StructuredWasmState σ}
    (h₁ : SilentSteps step k₁ s mid) (h₂ : SilentSteps step k₂ mid t) :
    SilentSteps step (k₁ + k₂) s t := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hStep hStore _ ih =>
    simpa [Nat.succ_add] using SilentSteps.succ hStep hStore (ih h₂)

theorem SilentSteps.single {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {s t : StructuredWasmState σ}
    (hStep : ∀ n, step n s = .inr t) (hStore : t.store = s.store) :
    SilentSteps step 1 s t :=
  .succ hStep hStore (.zero t)

theorem SilentSteps.atTime_eq {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {k : Nat} {s t : StructuredWasmState σ}
    (h : SilentSteps step k s t)
    {s0 : StructuredWasmState σ} {n : Nat}
    (hAt : atTime step s0 n = .inr s) :
    atTime step s0 (n + k) = .inr t ∧
    ∀ j, j ≤ k → ∃ mid, atTime step s0 (n + j) = .inr mid ∧ mid.store = s.store := by
  induction h generalizing n with
  | zero s' =>
    refine ⟨by simpa using hAt, fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    exact ⟨s', by simpa using hAt, rfl⟩
  | @succ k' s mid t hStep hStore hRest ih =>
    have hNext : atTime step s0 (n + 1) = .inr mid := by
      simp only [atTime_succ, hAt, hStep n]
    obtain ⟨hEnd, hInter⟩ := ih hNext
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hEnd, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨s, by simpa using hAt, rfl⟩
    | succ j' =>
      obtain ⟨m', hm', hmStore⟩ := hInter j' (Nat.le_of_succ_le_succ hj)
      exact ⟨m', by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hm', hmStore.trans hStore⟩

/-- Strictly positive bounded advancement whose intermediate states all have
either the starting store or the ending store. -/
def SimAdvance {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (s s' : StructuredWasmState σ) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧
    ∀ (s0 : StructuredWasmState σ) (t : Nat),
      atTime step s0 t = .inr s →
      atTime step s0 (t + k) = .inr s' ∧
      ∀ j, j < k → ∃ mid, atTime step s0 (t + j) = .inr mid ∧
        (mid.store = s.store ∨ mid.store = s'.store)

theorem SimAdvance.of_single {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {s s' : StructuredWasmState σ}
    (hStep : ∀ n, step n s = .inr s') :
    SimAdvance step s s' := by
  refine ⟨1, Nat.le_refl 1, fun s0 t hAt => ⟨by simp only [atTime_succ, hAt, hStep t], ?_⟩⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  exact ⟨s, by simpa using hAt, Or.inl rfl⟩

theorem SimAdvance.of_silent {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {k : Nat} {s s' : StructuredWasmState σ}
    (h : SilentSteps step k s s') (hk : 1 ≤ k) :
    SimAdvance step s s' := by
  refine ⟨k, hk, fun s0 t hAt => ?_⟩
  obtain ⟨hEnd, hInter⟩ := h.atTime_eq hAt
  refine ⟨hEnd, fun j hj => ?_⟩
  obtain ⟨mid, hMid, hStore⟩ := hInter j (Nat.le_of_lt hj)
  exact ⟨mid, hMid, Or.inl hStore⟩

theorem SimAdvance.of_single_silent {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {k : Nat} {s mid s' : StructuredWasmState σ}
    (hStep : ∀ n, step n s = .inr mid) (hSilent : SilentSteps step k mid s') :
    SimAdvance step s s' := by
  refine ⟨1 + k, by omega, fun s0 t hAt => ?_⟩
  have h1 : atTime step s0 (t + 1) = .inr mid := by simp only [atTime_succ, hAt, hStep t]
  obtain ⟨hEnd, hInter⟩ := hSilent.atTime_eq h1
  refine ⟨by simpa [Nat.add_assoc] using hEnd, fun j hj => ?_⟩
  cases j with
  | zero => exact ⟨s, by simpa using hAt, Or.inl rfl⟩
  | succ j' =>
    obtain ⟨m', hm', hmStore⟩ := hInter j' (by omega)
    exact ⟨m', by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hm',
      Or.inr (hmStore.trans hSilent.store_eq.symm)⟩

theorem SimAdvance.of_silent_single {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {k : Nat} {s mid s' : StructuredWasmState σ}
    (hSilent : SilentSteps step k s mid) (hStep : ∀ n, step n mid = .inr s') :
    SimAdvance step s s' := by
  refine ⟨k + 1, by omega, fun s0 t hAt => ?_⟩
  obtain ⟨hMid, hInter⟩ := hSilent.atTime_eq hAt
  refine ⟨by rw [← Nat.add_assoc]; simp only [atTime_succ, hMid, hStep (t + k)], fun j hj => ?_⟩
  obtain ⟨m', hm', hmStore⟩ := hInter j (Nat.le_of_lt_succ hj)
  exact ⟨m', hm', Or.inl hmStore⟩

/-! ### Basic `Wasm.Locals` get/set helpers -/

theorem locals_set_get_eq {loc loc' : Wasm.Locals} {slot : Nat} {v : Wasm.Value}
    (hSet : loc.set? slot v = some loc') :
    loc'.get slot = some v := by
  unfold Wasm.Locals.set? at hSet
  split at hSet
  · rename_i hlt
    cases hSet
    simp [Wasm.Locals.get, hlt]
  · split at hSet
    · rename_i hGe hlt
      cases hSet
      have hSub : slot - loc.params.length < loc.locals.length := by omega
      simp [Wasm.Locals.get, hGe, hlt, hSub]
    · cases hSet

theorem locals_set_param {loc : Wasm.Locals} {i : Nat} {v : Wasm.Value}
    (hlt : i < loc.params.length) :
    loc.set? i v = some { loc with params := loc.params.set i v } := by
  simp [Wasm.Locals.set?, hlt]

theorem locals_set_local {loc : Wasm.Locals} {j : Nat} {v : Wasm.Value}
    (hlt : j < loc.locals.length) :
    loc.set? (loc.params.length + j) v = some { loc with locals := loc.locals.set j v } := by
  have hNotParam : ¬ (loc.params.length + j < loc.params.length) := by omega
  have hInLocal : loc.params.length + j < loc.params.length + loc.locals.length := by omega
  simp [Wasm.Locals.set?, hNotParam, hInLocal]

/-! ### `targetStepWithTerminal` helpers for `localSet` and `localGet` -/

theorem targetStepWithTerminal_localSet {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    {store : Wasm.Store σ} {loc loc' : Wasm.Locals} {idx : Nat}
    {v : Wasm.Value} {vs : List Wasm.Value} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (hAtomic : isAtomic (.localSet idx) = true)
    (hVals : loc.values = v :: vs)
    (hSet : ({ loc with values := vs } : Wasm.Locals).set? idx v = some loc') :
    ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
      ⟨store, .running loc (.localSet idx :: rest), frames⟩ =
      .inr ⟨store, .running loc' rest, frames⟩ := by
  intro n
  have hExec : Wasm.execOne 1 mod store loc (.localSet idx) env = .Fallthrough store loc' := by
    simp only [Wasm.execOne.eq_def, hVals]
    have hSet' : loc.set? idx v = some { loc' with values := loc.values } := by
      unfold Wasm.Locals.set? at hSet ⊢
      dsimp only at hSet
      split at hSet
      · cases hSet; simp_all
      · split at hSet
        · cases hSet; simp_all
        · cases hSet
    have hLoc' : { loc' with values := vs } = loc' := by
      unfold Wasm.Locals.set? at hSet
      dsimp only at hSet
      split at hSet
      · cases hSet; rfl
      · split at hSet
        · cases hSet; rfl
        · cases hSet
    rw [hSet']
    simp [hLoc']
  simp [targetStepWithTerminal, hAtomic, hExec]

theorem targetStepWithTerminal_localGet {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    {store : Wasm.Store σ} {loc : Wasm.Locals} {idx : Nat} {v : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (hAtomic : isAtomic (.localGet idx) = true)
    (hGet : loc.get idx = some v) :
    ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
      ⟨store, .running loc (.localGet idx :: rest), frames⟩ =
      .inr ⟨store, .running { loc with values := v :: loc.values } rest, frames⟩ := by
  intro n
  have hExec : Wasm.execOne 1 mod store loc (.localGet idx) env =
      .Fallthrough store { loc with values := v :: loc.values } := by
    rw [Wasm.execOne.eq_def]
    simp only [hGet]
  simp [targetStepWithTerminal, hAtomic, hExec]

/-! ### Executing `wasmParamSets` (`parameterAssignments`) -/

private theorem exec_wasmParamSets_aux {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (hSetAtomic : ∀ i, isAtomic (.localSet i) = true)
    (store : Wasm.Store σ) (frames : List StructuredWasmFrame) (rest : Wasm.Program) :
    ∀ (k : Nat) (params : List Wasm.Value) (locals : List Wasm.Value)
      (argsRev rem : List Wasm.Value),
      k ≤ params.length →
      argsRev.length = k →
      SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env) k
        ⟨store, .running ⟨params, locals, argsRev ++ rem⟩ (wasmParamSets k ++ rest), frames⟩
        ⟨store, .running ⟨argsRev.reverse ++ params.drop k, locals, rem⟩ rest, frames⟩ := by
  intro k
  induction k with
  | zero =>
    intro params locals argsRev rem _ hLen
    cases argsRev with
    | nil =>
      simpa [wasmParamSets] using SilentSteps.zero
        (step := targetStepWithTerminal isAtomic trace terminal classifyTrap mod env)
        ⟨store, .running ⟨params, locals, rem⟩ rest, frames⟩
    | cons _ _ => simp at hLen
  | succ k ih =>
    intro params locals argsRev rem hLe hLen
    cases argsRev with
    | nil => simp at hLen
    | cons v vs =>
      have hVsLen : vs.length = k := by simpa using hLen
      have hLt : k < params.length := by omega
      have hProg : wasmParamSets (k + 1) ++ rest =
          .localSet k :: (wasmParamSets k ++ rest) := by
        simp [wasmParamSets, List.range_succ]
      rw [hProg]
      have hStep1 : ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
          ⟨store, .running ⟨params, locals, (v :: vs) ++ rem⟩
            (.localSet k :: (wasmParamSets k ++ rest)), frames⟩ =
          .inr ⟨store, .running ⟨params.set k v, locals, vs ++ rem⟩
            (wasmParamSets k ++ rest), frames⟩ := by
        apply targetStepWithTerminal_localSet (hSetAtomic k) rfl
        exact locals_set_param hLt
      have hRest := ih (params.set k v) locals vs rem (by simp [Nat.le_of_succ_le hLe]) hVsLen
      have hDropEq : (v :: vs).reverse ++ params.drop (k + 1) =
          vs.reverse ++ (params.set k v).drop k := by
        rw [List.reverse_cons, List.append_assoc]
        congr 1
        have hSetDrop : (params.set k v).drop k = v :: params.drop (k + 1) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx hi1 hi2
            cases idx with
            | zero => simp
            | succ idx' =>
              have hNe : k ≠ k + (idx' + 1) := by omega
              simp only [List.getElem_drop, List.getElem_cons_succ]
              rw [List.getElem_set_ne hNe]
              congr 1; omega
        rw [hSetDrop]; rfl
      rw [hDropEq]
      simpa [Nat.succ_eq_add_one, Nat.add_comm 1 k] using
        SilentSteps.succ hStep1 rfl hRest

theorem exec_wasmParamSets {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (hSetAtomic : ∀ i, isAtomic (.localSet i) = true)
    (store : Wasm.Store σ) (loc : Wasm.Locals) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) (p : Nat)
    (hParamsLen : loc.params.length = p) (hValsLen : loc.values.length = p) :
    SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env) p
      ⟨store, .running loc (wasmParamSets p ++ rest), frames⟩
      ⟨store, .running { loc with params := loc.values.reverse, values := [] } rest, frames⟩ := by
  rcases loc with ⟨params, locals, values⟩
  dsimp only at hParamsLen hValsLen ⊢
  have h := exec_wasmParamSets_aux (isAtomic := isAtomic) (trace := trace)
    (terminal := terminal) (classifyTrap := classifyTrap) (mod := mod) (env := env)
    hSetAtomic store frames rest p params locals values [] (by omega) hValsLen
  have hDrop : params.drop p = [] := List.drop_eq_nil_of_le (by omega)
  simpa [hDrop] using h

/-! ### Executing `wasmZeroValue` and `wasmLocalInits` (`localInitializations`) -/

theorem exec_wasmZeroValue {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (store : Wasm.Store σ) (loc : Wasm.Locals) (kind : Fir.Wasm.AbiKind)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hAtomic : ∀ inst ∈ wasmZeroValue kind, isAtomic inst = true) :
    SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env)
      (wasmZeroValue kind).length
      ⟨store, .running loc (wasmZeroValue kind ++ rest), frames⟩
      ⟨store, .running
        { loc with values := Wasm.ValueType.zero (abiKind kind) :: loc.values } rest, frames⟩ := by
  cases kind with
  | object | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | usize =>
    have hA : isAtomic (.const 0) = true := hAtomic (.const 0) (by simp [wasmZeroValue])
    change SilentSteps _ 1 _ _
    refine SilentSteps.single ?_ rfl
    intro n
    simp [wasmZeroValue, targetStepWithTerminal, hA, Wasm.execOne.eq_def, abiKind,
      FirTalos.valueType, AbiKind.valueType, Wasm.ValueType.zero]
  | uint64 =>
    have hA : isAtomic (.constI64 0) = true := hAtomic (.constI64 0) (by simp [wasmZeroValue])
    change SilentSteps _ 1 _ _
    refine SilentSteps.single ?_ rfl
    intro n
    simp [wasmZeroValue, targetStepWithTerminal, hA, Wasm.execOne.eq_def, abiKind,
      FirTalos.valueType, AbiKind.valueType, Wasm.ValueType.zero]
  | float =>
    have hA : isAtomic (.f64Const 0) = true := hAtomic (.f64Const 0) (by simp [wasmZeroValue])
    change SilentSteps _ 1 _ _
    refine SilentSteps.single ?_ rfl
    intro n
    simp [wasmZeroValue, targetStepWithTerminal, hA, Wasm.execOne.eq_def, abiKind,
      FirTalos.valueType, AbiKind.valueType, Wasm.ValueType.zero]
  | float32 =>
    have hA1 : isAtomic (.const 0) = true := hAtomic (.const 0) (by simp [wasmZeroValue])
    have hA2 : isAtomic .f32ReinterpretI32 = true :=
      hAtomic .f32ReinterpretI32 (by simp [wasmZeroValue])
    have hStep1 : ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
        ⟨store, .running loc (.const 0 :: .f32ReinterpretI32 :: rest), frames⟩ =
        .inr ⟨store, .running { loc with values := .i32 0 :: loc.values }
          (.f32ReinterpretI32 :: rest), frames⟩ := by
      intro n
      have hE : Wasm.execOne 1 mod store loc (.const 0) env =
          .Fallthrough store { loc with values := .i32 0 :: loc.values } := by
        simp [Wasm.execOne.eq_def]
      simp [targetStepWithTerminal, hA1, hE]
    have hStep2 : ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
        ⟨store, .running { loc with values := .i32 0 :: loc.values }
          (.f32ReinterpretI32 :: rest), frames⟩ =
        .inr ⟨store, .running
          { loc with values := Wasm.ValueType.zero (abiKind .float32) :: loc.values }
          rest, frames⟩ := by
      intro n
      have hE : Wasm.execOne 1 mod store { loc with values := .i32 0 :: loc.values }
          .f32ReinterpretI32 env =
          .Fallthrough store
            { loc with values := Wasm.ValueType.zero (abiKind .float32) :: loc.values } := by
        simp [Wasm.execOne.eq_def, abiKind, FirTalos.valueType, AbiKind.valueType,
          Wasm.ValueType.zero]
      simp [targetStepWithTerminal, hA2, hE]
    change SilentSteps _ 2 _ _
    exact SilentSteps.succ hStep1 rfl (SilentSteps.single hStep2 rfl)

theorem exec_wasmLocalInits {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (store : Wasm.Store σ) (f : Fir.Wasm.Function) (loc : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (hSetAtomic : ∀ i, isAtomic (.localSet i) = true)
    (hInitAtomic : ∀ inst ∈ wasmLocalInits f, isAtomic inst = true)
    (hParamsLen : loc.params.length = f.params.size)
    (hLocalsLen : loc.locals.length = f.locals.size) :
    ∃ k loc',
      SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env) k
        ⟨store, .running loc (wasmLocalInits f ++ rest), frames⟩
        ⟨store, .running loc' rest, frames⟩ ∧
      loc'.params = loc.params ∧
      loc'.values = loc.values ∧
      loc'.locals.length = f.locals.size ∧
      ∀ (j : Nat) (h : j < f.locals.size),
        containsFVar (localsNeedingInitialization f) (f.locals[j]'h).1 = true →
        loc'.locals[j]? = some (Wasm.ValueType.zero (abiKind (f.locals[j]'h).2)) := by
  let needed := localsNeedingInitialization f
  let slotCode : Nat → Wasm.Program := fun j =>
    match f.locals[j]? with
    | some (fvarId, kind) =>
      if containsFVar needed fvarId then wasmZeroValue kind ++ [.localSet (f.params.size + j)]
      else []
    | none => []
  have hGo : ∀ (n : Nat), n ≤ f.locals.size →
      (∀ inst ∈ (List.range n).flatMap slotCode, isAtomic inst = true) →
      ∃ k loc',
        SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env) k
          ⟨store, .running loc ((List.range n).flatMap slotCode ++ rest), frames⟩
          ⟨store, .running loc' rest, frames⟩ ∧
        loc'.params = loc.params ∧
        loc'.values = loc.values ∧
        loc'.locals.length = f.locals.size ∧
        ∀ (j : Nat) (h : j < n) (hj : j < f.locals.size),
          containsFVar needed (f.locals[j]'hj).1 = true →
          loc'.locals[j]? = some (Wasm.ValueType.zero (abiKind (f.locals[j]'hj).2)) := by
    intro n hn hAt
    induction n generalizing rest with
    | zero =>
      exact ⟨0, loc, by simpa using SilentSteps.zero _, rfl, rfl, hLocalsLen,
        fun _ h => by omega⟩
    | succ n ih =>
      have hlt : n < f.locals.size := by omega
      have hSplit : (List.range (n + 1)).flatMap slotCode ++ rest =
          (List.range n).flatMap slotCode ++ (slotCode n ++ rest) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
      have hAtPre : ∀ inst ∈ (List.range n).flatMap slotCode, isAtomic inst = true := by
        intro inst hi
        apply hAt inst
        rw [List.range_succ, List.flatMap_append]
        exact List.mem_append_left _ hi
      have hAtCur : ∀ inst ∈ slotCode n, isAtomic inst = true := by
        intro inst hi
        apply hAt inst
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact List.mem_append_right _ hi
      obtain ⟨k1, midLoc, hS1, hP1, hV1, hL1, hAgree1⟩ :=
        ih (Nat.le_of_succ_le hn) hAtPre (rest := slotCode n ++ rest)
      rw [hSplit]
      have hSlotDef : slotCode n =
          match f.locals[n]'hlt with
          | (fvarId, kind) =>
            if containsFVar needed fvarId then
              wasmZeroValue kind ++ [.localSet (f.params.size + n)]
            else [] := by
        simp [slotCode, Array.getElem?_eq_getElem hlt]
      cases hEntry : f.locals[n]'hlt with
      | mk fvarId kind =>
        rw [hEntry] at hSlotDef
        dsimp only at hSlotDef
        by_cases hNeed : containsFVar needed fvarId = true
        · rw [ite_eq_left hNeed] at hSlotDef
          have hZeroAt : ∀ inst ∈ wasmZeroValue kind, isAtomic inst = true := by
            intro inst hi
            apply hAtCur inst
            rw [hSlotDef]
            exact List.mem_append_left _ hi
          have hZeroSteps := exec_wasmZeroValue (isAtomic := isAtomic) (trace := trace)
            (terminal := terminal) (classifyTrap := classifyTrap) (mod := mod) (env := env)
            store midLoc kind (.localSet (f.params.size + n) :: rest) frames hZeroAt
          have hSetIdx : midLoc.params.length + n = f.params.size + n := by
            rw [hP1, hParamsLen]
          have hSetStep : ∀ m, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env m
              ⟨store, .running
                { midLoc with values := Wasm.ValueType.zero (abiKind kind) :: midLoc.values }
                (.localSet (f.params.size + n) :: rest), frames⟩ =
              .inr ⟨store, .running
                { midLoc with locals := midLoc.locals.set n (Wasm.ValueType.zero (abiKind kind)) }
                rest, frames⟩ := by
            apply targetStepWithTerminal_localSet (hSetAtomic (f.params.size + n)) rfl
            rw [← hSetIdx]
            exact locals_set_local (by dsimp only; omega)
          have hStep2 : SilentSteps
              (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env)
              ((wasmZeroValue kind).length + 1)
              ⟨store, .running midLoc (slotCode n ++ rest), frames⟩
              ⟨store, .running
                { midLoc with locals := midLoc.locals.set n (Wasm.ValueType.zero (abiKind kind)) }
                rest, frames⟩ := by
            rw [hSlotDef, List.append_assoc]
            exact hZeroSteps.trans (SilentSteps.single hSetStep rfl)
          refine ⟨k1 + ((wasmZeroValue kind).length + 1),
            { midLoc with locals := midLoc.locals.set n (Wasm.ValueType.zero (abiKind kind)) },
            hS1.trans hStep2, hP1, hV1, by simp [hL1], ?_⟩
          intro j hj hjSize hNeedJ
          by_cases hjEq : j = n
          · subst hjEq
            simp [hEntry, hL1, hjSize]
          · have hjLt : j < n := by omega
            have hGetSet : (midLoc.locals.set n (Wasm.ValueType.zero (abiKind kind)))[j]? =
                midLoc.locals[j]? := by
              rw [List.getElem?_set_ne (by omega)]
            rw [hGetSet]
            exact hAgree1 j hjLt hjSize hNeedJ
        · rw [ite_eq_right hNeed] at hSlotDef
          refine ⟨k1, midLoc, by simpa [hSlotDef] using hS1, hP1, hV1, hL1, ?_⟩
          intro j hj hjSize hNeedJ
          by_cases hjEq : j = n
          · subst hjEq
            rw [hEntry] at hNeedJ
            exact False.elim (hNeed hNeedJ)
          · exact hAgree1 j (by omega) hjSize hNeedJ
  obtain ⟨k, loc', hS, hP, hV, hL, hA⟩ := hGo f.locals.size (Nat.le_refl _) hInitAtomic
  exact ⟨k, loc', hS, hP, hV, hL, fun j hj hNeed => hA j hj hj hNeed⟩

/-! ### Unwinding control frames and compressed tail-call chains -/

/-- The residual program of a compressed tail-call frame in `pre`. -/
inductive TailReturnRest (f : Fir.Wasm.Function) : Wasm.Program → Prop where
  | direct (tail : Wasm.Program) : TailReturnRest f (.ret :: tail)
  | roundTrip (slot : Nat) (tail : Wasm.Program) :
      f.results.size = 1 →
      slot < f.params.size + f.locals.size →
      TailReturnRest f (.localSet slot :: .localGet slot :: .ret :: tail)

/-- A non-call structured control frame (block, conditional, or loop). -/
def IsControlFrame : StructuredWasmFrame → Prop
  | .label _ _ _ => True
  | .loop _ _ _ _ _ => True
  | .call _ _ _ _ => False

/-- Zero or more compressed tail-call frames of the same function `f` in `pre`,
each optionally carrying saved inner structured-control frames below its `.call`. -/
inductive TailFrameChain (f : Fir.Wasm.Function) : List StructuredWasmFrame → Prop where
  | nil : TailFrameChain f []
  | cons {callerLocals : Wasm.Locals} {rest : Wasm.Program}
      {savedCtrl tail : List StructuredWasmFrame}
      (hParamsLen : callerLocals.params.length = f.params.size)
      (hLocalsLen : callerLocals.locals.length = f.locals.size)
      (hRest : TailReturnRest f rest)
      (hCtrl : ∀ fr ∈ savedCtrl, IsControlFrame fr)
      (hTail : TailFrameChain f tail) :
      TailFrameChain f
        (.call f.results.size [] callerLocals rest :: (savedCtrl ++ tail))

theorem unwind_control_return {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (store : Wasm.Store σ) (vals : List Wasm.Value)
    (ctrl outer : List StructuredWasmFrame)
    (hCtrl : ∀ fr ∈ ctrl, IsControlFrame fr) :
    SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env) ctrl.length
      ⟨store, .returning vals, ctrl ++ outer⟩
      ⟨store, .returning vals, outer⟩ := by
  induction ctrl with
  | nil => exact SilentSteps.zero _
  | cons fr rest ih =>
    have hFr := hCtrl fr (List.mem_cons_self ..)
    have hRest := ih (fun x hx => hCtrl x (List.mem_cons_of_mem _ hx))
    cases fr with
    | label r b p =>
      exact SilentSteps.succ (fun _ => rfl) rfl hRest
    | loop p r b body restP =>
      exact SilentSteps.succ (fun _ => rfl) rfl hRest
    | call _ _ _ _ => cases hFr

theorem unwind_tailFrameChain {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (hGetAtomic : ∀ i, isAtomic (.localGet i) = true)
    (hSetAtomic : ∀ i, isAtomic (.localSet i) = true)
    {f : Fir.Wasm.Function} {tailFrames : List StructuredWasmFrame}
    (hChain : TailFrameChain f tailFrames)
    (store : Wasm.Store σ) (vals : List Wasm.Value)
    (hValsLen : vals.length = f.results.size)
    (outer : List StructuredWasmFrame) :
    ∃ k, SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env) k
      ⟨store, .returning vals, tailFrames ++ outer⟩
      ⟨store, .returning vals, outer⟩ := by
  induction hChain with
  | nil => exact ⟨0, SilentSteps.zero _⟩
  | @cons callerLocals rest savedCtrl tail hParamsLen hLocalsLen hRest hCtrl _ ih =>
    obtain ⟨kTail, hTailSteps⟩ := ih
    have hTake : vals.take f.results.size ++ [] = vals := by
      simp [List.take_of_length_le (Nat.le_of_eq hValsLen)]
    have hPopCall : ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
        ⟨store, .returning vals,
          .call f.results.size [] callerLocals rest :: (savedCtrl ++ (tail ++ outer))⟩ =
        .inr ⟨store, .running { callerLocals with values := vals } rest,
          savedCtrl ++ (tail ++ outer)⟩ := by
      intro n
      simp [targetStepWithTerminal, hTake]
    have hCtrlSteps := unwind_control_return (isAtomic := isAtomic) (trace := trace)
      (terminal := terminal) (classifyTrap := classifyTrap) (mod := mod) (env := env)
      store vals savedCtrl (tail ++ outer) hCtrl
    cases hRest with
    | direct extraTail =>
      have hRetStep : ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
          ⟨store, .running { callerLocals with values := vals } (.ret :: extraTail),
            savedCtrl ++ (tail ++ outer)⟩ =
          .inr ⟨store, .returning vals, savedCtrl ++ (tail ++ outer)⟩ := fun _ => rfl
      refine ⟨1 + 1 + savedCtrl.length + kTail, ?_⟩
      have hAll := ((SilentSteps.single hPopCall rfl).trans
        (SilentSteps.single hRetStep rfl)).trans (hCtrlSteps.trans hTailSteps)
      simpa [List.cons_append, List.append_assoc, Nat.add_assoc] using hAll
    | @roundTrip slot extraTail hRes1 hSlot =>
      cases vals with
      | nil => simp [hRes1] at hValsLen
      | cons v vs =>
        cases vs with
        | cons _ _ => simp [hRes1] at hValsLen
        | nil =>
          have hSetExists : ∃ loc', ({ callerLocals with values := [] } : Wasm.Locals).set? slot v = some loc' := by
            by_cases h1 : slot < callerLocals.params.length
            · exact ⟨{ callerLocals with params := callerLocals.params.set slot v, values := [] },
                by simp [Wasm.Locals.set?, h1]⟩
            · have h2 : slot < callerLocals.params.length + callerLocals.locals.length := by omega
              exact ⟨{ callerLocals with locals := callerLocals.locals.set (slot - callerLocals.params.length) v, values := [] },
                by simp [Wasm.Locals.set?, h1, h2]⟩
          obtain ⟨loc', hSet⟩ := hSetExists
          have hLocVals : loc'.values = [] := by
            by_cases h1 : slot < callerLocals.params.length
            · simp only [Wasm.Locals.set?, h1, ↓reduceIte, Option.some.injEq] at hSet
              subst loc'; rfl
            · have h2 : slot < callerLocals.params.length + callerLocals.locals.length := by omega
              simp only [Wasm.Locals.set?, h1, h2, ↓reduceIte, Option.some.injEq] at hSet
              subst loc'; rfl
          have hStepSet := targetStepWithTerminal_localSet (isAtomic := isAtomic)
            (trace := trace) (terminal := terminal) (classifyTrap := classifyTrap)
            (mod := mod) (env := env) (store := store)
            (loc := { callerLocals with values := [v] }) (idx := slot)
            (v := v) (vs := []) (rest := .localGet slot :: .ret :: extraTail)
            (frames := savedCtrl ++ (tail ++ outer))
            (hSetAtomic slot) rfl hSet
          have hStepGet := targetStepWithTerminal_localGet (isAtomic := isAtomic)
            (trace := trace) (terminal := terminal) (classifyTrap := classifyTrap)
            (mod := mod) (env := env) (store := store)
            (loc := loc') (idx := slot) (v := v) (rest := .ret :: extraTail)
            (frames := savedCtrl ++ (tail ++ outer))
            (hGetAtomic slot) (locals_set_get_eq hSet)
          have hStepRet : ∀ n, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
              ⟨store, .running { loc' with values := v :: loc'.values } (.ret :: extraTail),
                savedCtrl ++ (tail ++ outer)⟩ =
              .inr ⟨store, .returning [v], savedCtrl ++ (tail ++ outer)⟩ := by
            intro n
            simp [targetStepWithTerminal, hLocVals]
          refine ⟨1 + 1 + 1 + 1 + savedCtrl.length + kTail, ?_⟩
          have hAll := ((((SilentSteps.single hPopCall rfl).trans
            (SilentSteps.single hStepSet rfl)).trans
            (SilentSteps.single hStepGet rfl)).trans
            (SilentSteps.single hStepRet rfl)).trans
            (hCtrlSteps.trans hTailSteps)
          simpa [List.cons_append, List.append_assoc, Nat.add_assoc] using hAll

theorem unwind_break_control {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    (store : Wasm.Store σ) (loc : Wasm.Locals) (extra : Nat)
    (ctrl outer : List StructuredWasmFrame)
    (hCtrl : ∀ fr ∈ ctrl, IsControlFrame fr) :
    SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap mod env) ctrl.length
      ⟨store, .breaking (ctrl.length + extra) loc, ctrl ++ outer⟩
      ⟨store, .breaking extra loc, outer⟩ := by
  induction ctrl with
  | nil => simpa using SilentSteps.zero _
  | cons fr rest ih =>
    have hFr := hCtrl fr (List.mem_cons_self ..)
    have hRest := ih (fun x hx => hCtrl x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, Nat.succ_add, List.cons_append]
    cases fr with
    | label _ _ _ => exact SilentSteps.succ (fun _ => rfl) rfl hRest
    | loop _ _ _ _ _ => exact SilentSteps.succ (fun _ => rfl) rfl hRest
    | call _ _ _ _ => cases hFr

/-! ### Atomic `Wasm.execOne` agreement & stack height preservation -/

/-- Symbolic instructions that are neither local accesses, calls, nor structured
control flow (they inspect only `store`, `mod.memory`, and `locals.values`). -/
def IsNonLocalSimpleOp : Fir.Wasm.Instruction → Prop
  | .localGet _ | .localGetObject _ | .localSet _ | .call _
  | .block _ _ | .loop _ _ | .ifElse _ _ | .br _ | .ret => False
  | _ => True

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem option_mapM_some_ok {ε α β : Type} {f : α → Except ε β} {a : α} {ob : Option β}
    (h : Option.mapM f (some a) = .ok ob) : ∃ b, f a = .ok b ∧ ob = some b := by
  simp only [Option.mapM, Functor.map, Except.map] at h
  cases hf : f a with
  | error _ => rw [hf] at h; cases h
  | ok b =>
    rw [hf] at h
    cases h
    exact ⟨b, rfl, rfl⟩

private theorem popKinds_length {fn : Name} {stack expected rem : OperandStack}
    (h : popKinds fn stack expected = .ok rem) :
    expected.length ≤ stack.length ∧ rem.length = stack.length - expected.length := by
  unfold popKinds at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · simp at h
  · rename_i hGe
    split at h
    · simp only [Except.ok.injEq] at h
      subst rem
      exact ⟨by omega, by simp⟩
    · simp at h

private theorem checkUnaryPhysical_height {ctx : CheckContext} {stack : OperandStack}
    {input : Fir.Wasm.ValueType} {result : AbiKind} {flow : Flow}
    (h : checkUnaryPhysical ctx (some stack) input result = .ok flow) :
    ∃ stack', flow.fallthrough = some stack' ∧ 1 ≤ stack.length ∧ stack'.length = stack.length := by
  unfold checkUnaryPhysical at h
  obtain ⟨os, hos, hRet⟩ := except_bind_ok h
  obtain ⟨s', hs', rfl⟩ := option_mapM_some_ok hos
  cases hRet
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hs'
  split at hs'
  · simp at hs'
  · rename_i hNonEmpty
    cases hLast : stack.getLast? with
    | none => simp [hLast] at hs'
    | some operand =>
      simp only [hLast] at hs'
      split at hs'
      · cases hs'
        have hPos : 1 ≤ stack.length := by
          cases stack with
          | nil => simp at hNonEmpty
          | cons _ _ => simp
        exact ⟨stack.take (stack.length - 1) ++ [result], rfl, hPos, by simp; omega⟩
      · simp at hs'

private theorem checkBinaryPhysical_height {ctx : CheckContext} {stack : OperandStack}
    {input : Fir.Wasm.ValueType} {result : AbiKind} {flow : Flow}
    (h : checkBinaryPhysical ctx (some stack) input result = .ok flow) :
    ∃ stack', flow.fallthrough = some stack' ∧ 2 ≤ stack.length ∧ stack'.length = stack.length - 1 := by
  unfold checkBinaryPhysical at h
  obtain ⟨os, hos, hRet⟩ := except_bind_ok h
  obtain ⟨s', hs', rfl⟩ := option_mapM_some_ok hos
  cases hRet
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hs'
  split at hs'
  · simp at hs'
  · rename_i hGe
    split at hs'
    · cases hs'
      exact ⟨stack.take (stack.length - 2) ++ [result], rfl, by omega, by simp; omega⟩
    · simp at hs'

private theorem checkLoadPhysical_height {ctx : CheckContext} {stack : OperandStack}
    {result : AbiKind} {flow : Flow}
    (h : checkLoadPhysical ctx (some stack) result = .ok flow) :
    ∃ stack', flow.fallthrough = some stack' ∧ 1 ≤ stack.length ∧ stack'.length = stack.length := by
  unfold checkLoadPhysical at h
  dsimp only at h
  split at h
  · obtain ⟨os, hos, hRet⟩ := except_bind_ok h
    obtain ⟨s', hs', rfl⟩ := option_mapM_some_ok hos
    cases hRet
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hs'
    split at hs'
    · simp at hs'
    · rename_i hNonEmpty
      cases hLast : stack.getLast? with
      | none => simp [hLast] at hs'
      | some addr =>
        simp only [hLast] at hs'
        split at hs'
        · cases hs'
          have hPos : 1 ≤ stack.length := by
            cases stack with
            | nil => simp at hNonEmpty
            | cons _ _ => simp
          exact ⟨stack.take (stack.length - 1) ++ [result], rfl, hPos, by simp; omega⟩
        · simp at hs'
  · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem checkStorePhysical_height {ctx : CheckContext} {stack : OperandStack}
    {value : AbiKind} {flow : Flow}
    (h : checkStorePhysical ctx (some stack) value = .ok flow) :
    ∃ stack', flow.fallthrough = some stack' ∧ 2 ≤ stack.length ∧ stack'.length = stack.length - 2 := by
  unfold checkStorePhysical at h
  dsimp only at h
  split at h
  · obtain ⟨os, hos, hRet⟩ := except_bind_ok h
    obtain ⟨rem, hPop, rfl⟩ := option_mapM_some_ok hos
    cases hRet
    obtain ⟨hLen, hRem⟩ := popKinds_length hPop
    exact ⟨rem, rfl, by simpa using hLen, by simpa using hRem⟩
  · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Outcome correspondence for `Wasm.execOne 1` between two modules with the
same memory and two `Wasm.Locals` with the same operand stack. -/
def ExecOneSame {σ : Type} (preLoc postLoc : Wasm.Locals)
    (rPre rPost : Wasm.Continuation σ) : Prop :=
  match rPre, rPost with
  | .Fallthrough s1 l1, .Fallthrough s2 l2 =>
    s1 = s2 ∧ l1 = { preLoc with values := l1.values } ∧ l2 = { postLoc with values := l1.values }
  | .Trap s1 m1, .Trap s2 m2 => s1 = s2 ∧ m1 = m2
  | .Invalid _, .Invalid _ => True
  | .OutOfFuel, .OutOfFuel => True
  | .Return _ _, .Return _ _ => True
  | .Break _ _ _, .Break _ _ _ => True
  | .ReturnCall _ _ _, .ReturnCall _ _ _ => True
  | .Throwing _ _ _ _, .Throwing _ _ _ _ => True
  | _, _ => False

set_option maxHeartbeats 2000000 in
/-- Any non-local, non-call, non-control symbolic instruction adapts to a Wasm
instruction whose `Wasm.execOne 1` depends only on `mod.memory`, `store`, and
`locals.values` (preserving `params` and `locals`), and preserves the checked
operand stack height on `.Fallthrough`. -/
theorem execOne_nonLocal_agree_and_height {σ : Type}
    {m : Fir.Wasm.Module} {f : Fir.Wasm.Function} {labels : LabelContext}
    {op : Fir.Wasm.Instruction} {wInst : Wasm.Instruction}
    {ctx : CheckContext} {stack : OperandStack} {flow : Flow}
    {preMod postMod : Wasm.Module} {env : Wasm.HostEnv σ}
    {store : Wasm.Store σ} {preLoc postLoc : Wasm.Locals}
    (hSimple : IsNonLocalSimpleOp op)
    (hAdapt : FirTalos.instruction m f labels op = .ok wInst)
    (hCheck : checkInstruction ctx (some stack) op = .ok flow)
    (hMem : preMod.memory = postMod.memory)
    (hVals : preLoc.values = postLoc.values)
    (hLen : preLoc.values.length = stack.length) :
    IsEmittedAtomicInstruction wInst ∧
    ExecOneSame preLoc postLoc
      (Wasm.execOne 1 preMod store preLoc wInst env)
      (Wasm.execOne 1 postMod store postLoc wInst env) ∧
    (∀ nextStore nextPre,
      Wasm.execOne 1 preMod store preLoc wInst env = .Fallthrough nextStore nextPre →
      ∃ stack', flow.fallthrough = some stack' ∧ nextPre.values.length = stack'.length) := by
  have hMemIs64 : preMod.memIs64 = postMod.memIs64 := by
    simp [Wasm.Module.memIs64, hMem]
  have hMemCap : store.memoryCap preMod 0 = store.memoryCap postMod 0 := by
    simp [Wasm.Store.memoryCap, Wasm.Module.memoryCap, hMem]
  rcases preLoc with ⟨p1, l1, vs⟩
  rcases postLoc with ⟨p2, l2, vs2⟩
  dsimp only at hVals hLen
  subst vs2
  cases op
  -- Excluded cases
  case localGet | localGetObject | localSet | call | block | loop | ifElse | br | ret =>
    cases hSimple
  -- Constants
  case i32Const kind val =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at hCheck
    split at hCheck
    · cases hCheck
      refine ⟨trivial, by simp [Wasm.execOne.eq_def, ExecOneSame], ?_⟩
      intro ns np hE
      simp only [Wasm.execOne.eq_def, Wasm.Continuation.Fallthrough.injEq] at hE
      rcases hE with ⟨_, rfl⟩
      exact ⟨stack ++ [kind], rfl, by simp [hLen]⟩
    · simp at hCheck
  case i64Const kind val =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at hCheck
    split at hCheck
    · cases hCheck
      refine ⟨trivial, by simp [Wasm.execOne.eq_def, ExecOneSame], ?_⟩
      intro ns np hE
      simp only [Wasm.execOne.eq_def, Wasm.Continuation.Fallthrough.injEq] at hE
      rcases hE with ⟨_, rfl⟩
      exact ⟨stack ++ [kind], rfl, by simp [hLen]⟩
    · simp at hCheck
  case f32Const val =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck
    cases hCheck
    refine ⟨trivial, by simp [Wasm.execOne.eq_def, ExecOneSame], ?_⟩
    intro ns np hE
    simp only [Wasm.execOne.eq_def, Wasm.Continuation.Fallthrough.injEq] at hE
    rcases hE with ⟨_, rfl⟩
    exact ⟨stack ++ [.float32], rfl, by simp [hLen]⟩
  case f64Const val =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hCheck
    cases hCheck
    refine ⟨trivial, by simp [Wasm.execOne.eq_def, ExecOneSame], ?_⟩
    intro ns np hE
    simp only [Wasm.execOne.eq_def, Wasm.Continuation.Fallthrough.injEq] at hE
    rcases hE with ⟨_, rfl⟩
    exact ⟨stack ++ [.float], rfl, by simp [hLen]⟩
  -- Globals
  case globalGet idx kind =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at hCheck
    cases hg : ctx.globalKinds[idx]? with
    | none => simp [hg] at hCheck
    | some expected =>
      simp only [hg] at hCheck
      split at hCheck
      · cases hCheck
        refine ⟨trivial, ?_, ?_⟩
        · cases hst : store.globals.globals[idx]? <;> simp [Wasm.execOne.eq_def, hst, ExecOneSame]
        · intro ns np hE
          cases hst : store.globals.globals[idx]? <;> simp [Wasm.execOne.eq_def, hst] at hE
          rcases hE with ⟨_, rfl⟩
          exact ⟨stack ++ [kind], rfl, by simp [hLen]⟩
      · simp at hCheck
  case globalSet idx kind =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hCheck
    cases hg : ctx.globalKinds[idx]? with
    | none => simp [hg] at hCheck
    | some expected =>
      simp only [hg] at hCheck
      split at hCheck
      · cases hPop : popKinds ctx.function.name stack [kind] with
        | error _ => simp [hPop] at hCheck
        | ok rem =>
          simp only [hPop, Except.ok.injEq] at hCheck
          cases hCheck
          obtain ⟨hPopGe, hPopLen⟩ := popKinds_length hPop
          refine ⟨trivial, ?_, ?_⟩
          · simp only [Wasm.execOne.eq_def]
            split
            · cases hst : store.globals.globals[idx]? <;> simp [ExecOneSame]
            · simp [ExecOneSame]
          · intro ns np hE
            simp only [Wasm.execOne.eq_def] at hE
            split at hE
            · cases hst : store.globals.globals[idx]? <;> simp [hst] at hE
              rcases hE with ⟨_, rfl⟩
              exact ⟨rem, rfl, by simp at hLen hPopLen ⊢; omega⟩
            · cases hE
      · simp at hCheck
  -- Unreachable
  case unreachable =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    refine ⟨trivial, by simp [Wasm.execOne.eq_def, ExecOneSame], ?_⟩
    intro ns np hE
    simp [Wasm.execOne.eq_def] at hE
  -- Memory size & grow
  case memorySize =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at hCheck
    split at hCheck
    · cases hCheck
      refine ⟨trivial, by simp [Wasm.execOne.eq_def, hMemIs64, ExecOneSame], ?_⟩
      intro ns np hE
      simp only [Wasm.execOne.eq_def, Wasm.Continuation.Fallthrough.injEq] at hE
      rcases hE with ⟨_, rfl⟩
      exact ⟨stack ++ [.uint32], rfl, by simp [hLen]⟩
    · simp at hCheck
  case memoryGrow =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hCheck
    split at hCheck
    · cases hPop : popKinds ctx.function.name stack [.uint32] with
      | error _ => simp [hPop] at hCheck
      | ok rem =>
        simp only [hPop, Except.ok.injEq] at hCheck
        cases hCheck
        obtain ⟨hPopGe, hPopLen⟩ := popKinds_length hPop
        refine ⟨trivial, ?_, ?_⟩
        · simp only [Wasm.execOne.eq_def, hMemCap]
          split
          · split <;> simp [ExecOneSame]
          · split
            · simp [ExecOneSame]
            · split <;> simp [ExecOneSame]
          · simp [ExecOneSame]
        · intro ns np hE
          simp only [Wasm.execOne.eq_def] at hE
          split at hE
          · split at hE <;> (cases hE; exact ⟨rem ++ [.uint32], rfl, by simp at hLen hPopLen ⊢; omega⟩)
          · split at hE
            · cases hE; exact ⟨rem ++ [.uint32], rfl, by simp at hLen hPopLen ⊢; omega⟩
            · split at hE <;> (cases hE; exact ⟨rem ++ [.uint32], rfl, by simp at hLen hPopLen ⊢; omega⟩)
          · cases hE
    · simp at hCheck
  -- i32Eq (custom check in Validate)
  case i32Eq =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    unfold checkInstruction at hCheck
    obtain ⟨os, hos, hRet⟩ := except_bind_ok hCheck
    obtain ⟨s', hs', rfl⟩ := option_mapM_some_ok hos
    cases hRet
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hs'
    split at hs'
    · simp at hs'
    · rename_i hGe
      cases h0 : (stack.drop (stack.length - 2))[0]? with
      | none => simp [h0] at hs'
      | some left =>
        cases h1 : (stack.drop (stack.length - 2))[1]? with
        | none => simp [h0, h1] at hs'
        | some right =>
          simp only [h0, h1] at hs'
          split at hs'
          · cases hs'
            refine ⟨trivial, ?_, ?_⟩
            · simp only [Wasm.execOne.eq_def]
              split <;> simp [ExecOneSame]
            · intro ns np hE
              simp only [Wasm.execOne.eq_def] at hE
              split at hE <;> cases hE
              exact ⟨stack.take (stack.length - 2) ++ [.uint32], rfl, by simp at hLen ⊢; omega⟩
          · simp at hs'
  -- Reinterprets (custom check in Validate)
  case i32ReinterpretF32 result | i64ReinterpretF64 result
      | f32ReinterpretI32 result | f64ReinterpretI64 result =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    unfold checkInstruction at hCheck
    dsimp only at hCheck
    split at hCheck
    · obtain ⟨os, hos, hRet⟩ := except_bind_ok hCheck
      obtain ⟨s', hs', rfl⟩ := option_mapM_some_ok hos
      cases hRet
      simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hs'
      split at hs'
      · simp at hs'
      · cases hLast : stack.getLast? with
        | none => simp [hLast] at hs'
        | some operand =>
          simp only [hLast] at hs'
          split at hs'
          · cases hs'
            refine ⟨trivial, ?_, ?_⟩
            · simp only [Wasm.execOne.eq_def]
              split <;> simp [ExecOneSame]
            · intro ns np hE
              simp only [Wasm.execOne.eq_def] at hE
              split at hE <;> cases hE
              exact ⟨stack.take (stack.length - 1) ++ [result], rfl, by simp at hLen ⊢; omega⟩
          · simp at hs'
    · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hCheck
  -- Loads (result-annotated)
  case i32Load result off | i32Load8S result off | i32Load8U result off
      | i32Load16S result off | i32Load16U result off
      | i64Load result off | i64Load8S result off | i64Load8U result off
      | i64Load16S result off | i64Load16U result off
      | i64Load32S result off | i64Load32U result off =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Bind.bind, Except.bind] at hCheck
    split at hCheck
    · obtain ⟨stack', hFall, hPos, hSLen⟩ := checkLoadPhysical_height hCheck
      refine ⟨trivial, ?_, ?_⟩
      · simp only [Wasm.execOne.eq_def]
        split <;> (repeat' split) <;> simp [ExecOneSame]
      · intro ns np hE
        simp only [Wasm.execOne.eq_def] at hE
        split at hE <;> (repeat' split at hE) <;> cases hE
        all_goals exact ⟨stack', hFall, by simp at hLen ⊢; omega⟩
    · simp at hCheck
  -- Loads (f32 / f64)
  case f32Load off | f64Load off =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    obtain ⟨stack', hFall, hPos, hSLen⟩ := checkLoadPhysical_height hCheck
    refine ⟨trivial, ?_, ?_⟩
    · simp only [Wasm.execOne.eq_def]
      split <;> (repeat' split) <;> simp [ExecOneSame]
    · intro ns np hE
      simp only [Wasm.execOne.eq_def] at hE
      split at hE <;> (repeat' split at hE) <;> cases hE
      all_goals exact ⟨stack', hFall, by simp at hLen ⊢; omega⟩
  -- Stores (annotated)
  case i32Store8 val off | i32Store16 val off | i32Store val off
      | i64Store8 val off | i64Store16 val off | i64Store32 val off | i64Store val off =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Bind.bind, Except.bind] at hCheck
    split at hCheck
    · obtain ⟨stack', hFall, hGe2, hSLen⟩ := checkStorePhysical_height hCheck
      refine ⟨trivial, ?_, ?_⟩
      · simp only [Wasm.execOne.eq_def]
        split <;> (repeat' split) <;> simp [ExecOneSame]
      · intro ns np hE
        simp only [Wasm.execOne.eq_def] at hE
        split at hE <;> (repeat' split at hE) <;> cases hE
        all_goals exact ⟨stack', hFall, by simp at hLen ⊢; omega⟩
    · simp at hCheck
  -- Stores (f32 / f64)
  case f32Store off | f64Store off =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    obtain ⟨stack', hFall, hGe2, hSLen⟩ := checkStorePhysical_height hCheck
    refine ⟨trivial, ?_, ?_⟩
    · simp only [Wasm.execOne.eq_def]
      split <;> (repeat' split) <;> simp [ExecOneSame]
    · intro ns np hE
      simp only [Wasm.execOne.eq_def] at hE
      split at hE <;> (repeat' split at hE) <;> cases hE
      all_goals exact ⟨stack', hFall, by simp at hLen ⊢; omega⟩
  -- Result-annotated unary conversions
  case i32WrapI64 result | i64ExtendI32S result | i64ExtendI32U result
      | i32Extend8S result | i32Extend16S result
      | i64Extend8S result | i64Extend16S result | i64Extend32S result
      | i32TruncF32S result | i32TruncF32U result | i32TruncSatF32S result | i32TruncSatF32U result
      | i32TruncF64S result | i32TruncF64U result | i32TruncSatF64S result | i32TruncSatF64U result
      | i64TruncF32S result | i64TruncF32U result | i64TruncSatF32S result | i64TruncSatF32U result
      | i64TruncF64S result | i64TruncF64U result | i64TruncSatF64S result | i64TruncSatF64U result =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    simp only [checkInstruction, Bind.bind, Except.bind] at hCheck
    split at hCheck
    · obtain ⟨stack', hFall, hPos, hSLen⟩ := checkUnaryPhysical_height hCheck
      refine ⟨trivial, ?_, ?_⟩
      · simp only [Wasm.execOne.eq_def]
        split <;> (repeat' split) <;> simp [ExecOneSame]
      · intro ns np hE
        simp only [Wasm.execOne.eq_def] at hE
        split at hE <;> (repeat' split at hE) <;> cases hE
        exact ⟨stack', hFall, by simp at hLen ⊢; omega⟩
    · simp at hCheck
  -- Plain unary ops
  case i32Eqz | i32Clz | i32Ctz | i32Popcnt | i64Eqz | i64Clz | i64Ctz | i64Popcnt
      | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt
      | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt
      | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U
      | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U
      | f32DemoteF64 | f64PromoteF32 =>
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    obtain ⟨stack', hFall, hPos, hSLen⟩ := checkUnaryPhysical_height hCheck
    refine ⟨trivial, ?_, ?_⟩
    · simp only [Wasm.execOne.eq_def]
      split <;> simp [ExecOneSame]
    · intro ns np hE
      simp only [Wasm.execOne.eq_def] at hE
      split at hE <;> cases hE
      exact ⟨stack', hFall, by simp at hLen ⊢; omega⟩
  -- All remaining cases are binary ops!
  all_goals
    simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdapt
    subst wInst
    obtain ⟨stack', hFall, hGe2, hSLen⟩ := checkBinaryPhysical_height hCheck
    refine ⟨trivial, ?_, ?_⟩
    · simp only [Wasm.execOne.eq_def]
      split <;> (repeat' split) <;> simp [ExecOneSame]
    · intro ns np hE
      simp only [Wasm.execOne.eq_def] at hE
      split at hE <;> (repeat' split at hE) <;> cases hE
      all_goals exact ⟨stack', hFall, by simp at hLen ⊢; omega⟩

/-- Imported calls execute identically in `pre` and `post` (same imports, same
host env, same operand stack) and preserve the checked stack height under
`HostAritySound`. -/
theorem execOne_importedCall_agree_and_height {σ : Type}
    {preMod postMod : Wasm.Module} {env : Wasm.HostEnv σ}
    {id : Nat} {imp : Wasm.ImportDecl}
    {store : Wasm.Store σ} {preLoc postLoc : Wasm.Locals}
    (hImports : preMod.imports = postMod.imports)
    (hImp : preMod.imports[id]? = some imp)
    (hVals : preLoc.values = postLoc.values)
    (hHostArity : HostAritySound preMod env) :
    ExecOneSame preLoc postLoc
      (Wasm.execOne 1 preMod store preLoc (.call id) env)
      (Wasm.execOne 1 postMod store postLoc (.call id) env) ∧
    (∀ nextStore nextPre,
      Wasm.execOne 1 preMod store preLoc (.call id) env = .Fallthrough nextStore nextPre →
      imp.params.length ≤ preLoc.values.length →
      nextPre.values.length = imp.results.length + (preLoc.values.length - imp.params.length)) := by
  have hImpPost : postMod.imports[id]? = some imp := by rw [← hImports]; exact hImp
  rcases preLoc with ⟨p1, l1, vs⟩
  rcases postLoc with ⟨p2, l2, vs2⟩
  dsimp only at hVals
  subst vs2
  cases hHf : env.funcs[id]? with
  | none =>
    refine ⟨by simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hImpPost, hHf, ExecOneSame], ?_⟩
    intro ns np hE
    simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hHf] at hE
  | some hf =>
    cases hInv : hf.invoke store (vs.take imp.params.length).reverse with
    | Return resVals after =>
      have hArity := hHostArity hImp hHf hInv
      refine ⟨by simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hImpPost, hHf, hInv, ExecOneSame], ?_⟩
      intro ns np hE hGe
      simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hHf, hInv,
        Wasm.Continuation.Fallthrough.injEq] at hE
      rcases hE with ⟨_, rfl⟩
      simp [List.length_take, List.length_drop, Nat.min_eq_left hArity]
    | Trap after msg =>
      refine ⟨by simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hImpPost, hHf, hInv, ExecOneSame], ?_⟩
      intro ns np hE
      simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hHf, hInv] at hE
    | Throw after tag args =>
      refine ⟨by simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hImpPost, hHf, hInv, ExecOneSame], ?_⟩
      intro ns np hE
      simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hHf, hInv] at hE

end FirTalos.TailCallRefinement
