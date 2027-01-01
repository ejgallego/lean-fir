module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkedRuns
public import FirTalos.HostedModel
public import FirTalos.HostedRuntimeLaws
public import FirTalos.TailCallRefinementSim
import all Fir.Wasm.Validate

/-! What the validator's checks say about the operand stack. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

/-! ## 4. Soundness of `FirTalos.instructions` and `FirTalos.adapt` -/

/-- Every reachable escaping branch in `branches` resolves in `aLabels` to a
label depth whose flag in `bLabels` is `true`. -/
def BranchesOk (aLabels : LabelContext) (bLabels : List Bool) (branches : List FVarId) : Prop :=
  ∀ lbl ∈ branches, ∃ d, findLabel? aLabels lbl = some d ∧ bLabels[d]? = some true

theorem popKinds_len {fn : Name} {stack expected rest : OperandStack}
    (h : popKinds fn stack expected = .ok rest) :
    expected.length ≤ stack.length ∧ rest.length = stack.length - expected.length := by
  unfold popKinds at h
  by_cases hLt : stack.length < expected.length
  · simp [hLt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨by omega, by simp⟩
    · cases h

theorem stackMatches_len {actual expected : OperandStack}
    (h : stackMatches actual expected = true) : actual.length = expected.length := by
  unfold stackMatches at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem stackEquivalent_len {left right : OperandStack}
    (h : stackEquivalent left right = true) : left.length = right.length := by
  unfold stackEquivalent at h
  simp only [Bool.and_eq_true] at h
  exact stackMatches_len h.1

theorem checkUnaryPhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {input : Fir.Wasm.ValueType} {result : AbiKind} {flow : Flow}
    (h : checkUnaryPhysical ctx (some stack) input result = .ok flow) :
    1 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 1 + 1) := by
  unfold checkUnaryPhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  by_cases hEmp : stack.isEmpty = true
  · simp only [hEmp, ↓reduceIte] at h; cases h
  · have hPos : 1 ≤ stack.length := by
      cases stack with
      | nil => simp at hEmp
      | cons _ _ => simp
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
    cases hLast : stack.getLast? with
    | none => rw [hLast] at h; cases h
    | some op =>
        rw [hLast] at h; dsimp only at h
        by_cases hCond : (op.valueType == input) = true
        · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          cases h
          refine ⟨hPos, ?_⟩
          simp only [Option.map_some, Option.some.injEq, List.length_append,
            List.length_take, List.length_singleton]
          omega
        · simp only [hCond] at h; cases h

theorem checkBinaryPhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {input : Fir.Wasm.ValueType} {result : AbiKind} {flow : Flow}
    (h : checkBinaryPhysical ctx (some stack) input result = .ok flow) :
    2 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 2 + 1) := by
  unfold checkBinaryPhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  by_cases hLt : stack.length < 2
  · simp only [hLt, ↓reduceIte] at h; cases h
  · simp only [hLt, ↓reduceIte] at h
    by_cases hCond : ((stack.drop (stack.length - 2)).all fun x => x.valueType == input) = true
    · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      cases h
      refine ⟨by omega, ?_⟩
      simp only [Option.map_some, Option.some.injEq, List.length_append,
        List.length_take, List.length_singleton]
      omega
    · simp only [hCond] at h; cases h

theorem checkLoadPhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {result : AbiKind} {flow : Flow}
    (h : checkLoadPhysical ctx (some stack) result = .ok flow) :
    1 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 1 + 1) := by
  unfold checkLoadPhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · by_cases hEmp : stack.isEmpty = true
    · simp only [hEmp, ↓reduceIte] at h; cases h
    · have hPos : 1 ≤ stack.length := by
        cases stack with
        | nil => simp at hEmp
        | cons _ _ => simp
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
      cases hLast : stack.getLast? with
      | none => rw [hLast] at h; cases h
      | some addr =>
          rw [hLast] at h; dsimp only at h
          by_cases hCond : (addr.valueType == Fir.Wasm.ValueType.i32) = true
          · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
            cases h
            refine ⟨hPos, ?_⟩
            simp only [Option.map_some, Option.some.injEq, List.length_append,
              List.length_take, List.length_singleton]
            omega
          · simp only [hCond] at h; cases h
  · cases h

theorem checkStorePhysical_ok {ctx : CheckContext} {stack : OperandStack}
    {value : AbiKind} {flow : Flow}
    (h : checkStorePhysical ctx (some stack) value = .ok flow) :
    2 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 2 + 0) := by
  unfold checkStorePhysical at h
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · cases hPop : popKinds ctx.function.name stack [.uint32, value] with
    | error _ => rw [hPop] at h; cases h
    | ok rest =>
        rw [hPop] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        cases h
        obtain ⟨hLe, hLen⟩ := popKinds_len hPop
        exact ⟨by simpa using hLe, by simp [hLen]⟩
  · cases h

theorem checkReinterpret_ok {ctx : CheckContext} {stack : OperandStack}
    {expected : AbiKind} {expectedVt : Fir.Wasm.ValueType} {result : AbiKind}
    {flow : Flow}
    (h : ((do
      let stack? ← (some stack).mapM fun (s : OperandStack) => do
        if s.isEmpty then throw (SymbolicError.stackUnderflow ctx.function.name [expected])
        let remaining := s.take (s.length - 1)
        let some operand := s.getLast? |
          throw (SymbolicError.stackUnderflow ctx.function.name [expected])
        unless operand.valueType == expectedVt do
          throw (SymbolicError.stackMismatch ctx.function.name [expected] [operand])
        return remaining ++ [result]
      return { fallthrough := stack? : Flow }) : Except SymbolicError Flow) = Except.ok flow) :
    1 ≤ stack.length ∧ flow.fallthrough.map List.length = some (stack.length - 1 + 1) := by
  simp only [Option.mapM, Option.mapM.eq_2, Bind.bind, Except.bind, Functor.map, Except.map] at h
  by_cases hEmp : stack.isEmpty = true
  · simp only [hEmp, ↓reduceIte] at h; cases h
  · have hPos : 1 ≤ stack.length := by
      cases stack with
      | nil => simp at hEmp
      | cons _ _ => simp
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
    cases hLast : stack.getLast? with
    | none => rw [hLast] at h; cases h
    | some op =>
        rw [hLast] at h; dsimp only at h
        by_cases hCond : (op.valueType == expectedVt) = true
        · simp only [hCond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          cases h
          refine ⟨hPos, ?_⟩
          simp only [Option.map_some, Option.some.injEq, List.length_append,
            List.length_take, List.length_singleton]
          omega
        · simp only [hCond] at h; cases h

theorem adapt_extract {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} (hAdapt : FirTalos.adapt source spell = .ok target) :
    Fir.Wasm.validateModule source = .ok () ∧
    source.functions.toList.mapM (FirTalos.function source) = .ok target.wasmModule.funcs ∧
    target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl := by
  unfold FirTalos.adapt at hAdapt
  cases hVal : Fir.Wasm.validateModule source with
  | error e => rw [hVal] at hAdapt; simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hAdapt
  | ok u =>
      cases u
      rw [hVal] at hAdapt
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hAdapt
      cases hFns : source.functions.toList.mapM (FirTalos.function source) with
      | error e => rw [hFns] at hAdapt; simp at hAdapt
      | ok fns =>
          rw [hFns] at hAdapt; dsimp only at hAdapt
          split at hAdapt
          · simp only [Except.ok.injEq] at hAdapt
            subst target
            exact ⟨rfl, rfl, rfl⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at hAdapt

theorem mapM_getElem?_eq_some {α β ε : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (hMap : xs.mapM f = .ok ys) :
    ∀ {i : Nat} {x : α}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil => intro i x hAt; simp at hAt
  | cons a rest ih =>
      simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at hMap
      cases hFa : f a with
      | error e => rw [hFa] at hMap; cases hMap
      | ok b =>
          rw [hFa] at hMap
          cases hRest : rest.mapM f with
          | error e => rw [hRest] at hMap; cases hMap
          | ok bs =>
              rw [hRest] at hMap
              cases hMap
              intro i x hAt
              cases i with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
                  subst x
                  exact ⟨b, rfl, hFa⟩
              | succ i =>
                  simp only [List.getElem?_cons_succ] at hAt ⊢
                  exact ih hRest hAt

theorem mapM_mem_exists {α β ε : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (hMap : xs.mapM f = .ok ys) :
    ∀ {y : β}, y ∈ ys → ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hMap
      subst ys
      intro _ h; cases h
  | cons a rest ih =>
      simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at hMap
      cases hFa : f a with
      | error e => rw [hFa] at hMap; cases hMap
      | ok b =>
          rw [hFa] at hMap
          cases hRest : rest.mapM f with
          | error e => rw [hRest] at hMap; cases hMap
          | ok bs =>
              rw [hRest] at hMap
              cases hMap
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨a, List.mem_cons_self, hFa⟩
              · obtain ⟨x, hx, hFx⟩ := ih hRest hy'
                exact ⟨x, List.mem_cons_of_mem a hx, hFx⟩

end FirTalos.Linking
