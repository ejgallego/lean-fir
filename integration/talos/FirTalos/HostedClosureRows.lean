module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedGeneralSimulationHelpers
import all FirTalos.HostedEntry
import all Fir.Wasm.Validate

/-!
# The rows of an application site

`siteRows` are the rows that the compiler makes for `let d := x raw`. Here is
what the simulation needs to know about them.

- `row_exact`: a row for the closure that needs no more arguments passes the
  captures and the arguments to the function and stores its result.
- `row_under`: a row for a closure that needs more arguments packs the captures
  and the arguments into a new closure.
- `rows_checked`: the validator has checked every row on the empty stack, and
  the code after the rows starts with the empty stack.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Lean.Compiler Fir.LeanIR
open Fir.Wasm FirTalos.Correctness
open private bind_success from FirTalos.HostedEntry

variable {ctx : Fir.Wasm.Context} {d : LCNF.LetDecl .impure} {x y : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {f : Name} {arity fixed : Nat} {rk : AbiKind} {ac : List Instruction} {aks : Array AbiKind}
  {vctx : CheckContext}

/-- The test of a row for `fixed` captures of `f`. -/
def rowTest (x : FVarId) (f : Name) (arity fixed : Nat) : List Instruction :=
  [.localGet x, .call (.runtime (.closureMatches f arity fixed))]

/-- The rows of the site with arguments of the kinds `aks`. -/
def kindRows (ctx : Fir.Wasm.Context) (d : LCNF.LetDecl .impure) (x : FVarId) (rk : AbiKind)
    (ac : List Instruction) (aks : Array AbiKind) : List (List Instruction × List Instruction) :=
  ctx.closureTargets.toList.flatMap fun target =>
    compileClosureCandidatesForTarget ctx.program d.fvarId x rk ac aks target

/-- The rows of the site `let d := x raw`. -/
def siteRows (ctx : Fir.Wasm.Context) (d : LCNF.LetDecl .impure) (x : FVarId) (raw : Array Spec.Arg) :
    List (List Instruction × List Instruction) :=
  match letValueKind d, compileArgs ctx raw with
  | .ok rk, .ok (ac, aks) => kindRows ctx d x rk ac aks
  | _, _ => []

/-- The code of the site is the chain of its rows, and it leaves the result in the slot of `d`. -/
theorem site_code {code : List Instruction} (rhs : d.value = .fvar x raw) (nonempty : raw.isEmpty = false)
    (compiled : compileCode ctx (.let d tail) = .ok code) :
    ∃ rk ac aks last rest, letValueKind d = .ok rk ∧ compileArgs ctx raw = .ok (ac, aks) ∧
      siteRows ctx d x raw = kindRows ctx d x rk ac aks ∧ compileCode ctx tail = .ok rest ∧
      last = compileClosureFallback ctx d.fvarId x rk ac aks ∧ code = compileClosureCandidateChainFrom last (siteRows ctx d x raw) ++
        [.localGet d.fvarId] ++ [.localSet d.fvarId] ++ rest := by
  obtain ⟨head, rest, first, cont, rfl⟩ := compileCode_let_inv compiled
  unfold compileLetValue at first
  rw [rhs] at first
  cases result : letValueKind d with
  | error => simp [result, bind, Except.bind] at first
  | ok rk =>
    cases localRead : getLocal ctx x with
    | error => simp [result, localRead, bind, Except.bind] at first
    | ok pair =>
      cases built : compileArgs ctx raw with
      | error => simp [result, localRead, built, bind, Except.bind] at first
      | ok args =>
        obtain ⟨ac, aks⟩ := args
        simp [result, localRead, built, nonempty, bind, Except.bind, pure, Except.pure] at first
        have rows : siteRows ctx d x raw = kindRows ctx d x rk ac aks := by simp only [siteRows, result, built]
        refine ⟨rk, ac, aks, compileClosureFallback ctx d.fvarId x rk ac aks, rest, rfl, rfl, rows, cont, rfl, ?_⟩
        rw [← first, rows]
        rfl

theorem kindRows_row {r : List Instruction × List Instruction} (mem : r ∈ kindRows ctx d x rk ac aks) :
    ∃ target ∈ ctx.closureTargets, ∃ params fixed, declarationParameterKinds? ctx.program target = some params ∧
      compileClosureCandidateAt d.fvarId x rk ac aks target params fixed = some r := by
  obtain ⟨target, inList, inRows⟩ := List.mem_flatMap.mp mem
  unfold compileClosureCandidatesForTarget at inRows
  split at inRows
  · cases inRows
  rename_i params found
  split at inRows
  · cases inRows
  obtain ⟨fixed, _, made⟩ := List.mem_filterMap.mp inRows
  exact ⟨target, Array.mem_toList_iff.mp inList, params, fixed, found, made⟩

/-- A row tests for one function, and its body loads the captures and the arguments before one call. -/
theorem candidate_shape {target : LCNF.Decl .impure} {params : Array AbiKind}
    {r : List Instruction × List Instruction}
    (made : compileClosureCandidateAt d.fvarId x rk ac aks target params fixed = some r) :
    r.1 = rowTest x target.name params.size fixed ∧ ∃ callee,
      r.2 = compileFixedClosureFields x target params.size fixed params ++ ac ++ [.call callee, .localSet d.fvarId] := by
  unfold compileClosureCandidateAt at made
  simp only [bind, Option.bind] at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made
  · split at made <;> cases made
    exact ⟨rfl, _, rfl⟩
  · split at made <;> try contradiction
    dsimp only at made
    split at made <;> cases made
    exact ⟨rfl, _, rfl⟩

theorem kindRows_test {r : List Instruction × List Instruction} (mem : r ∈ kindRows ctx d x rk ac aks) :
    ∃ g n k, r.1 = rowTest x g n k := by
  obtain ⟨target, _, params, fixed, _, made⟩ := kindRows_row mem
  exact ⟨_, _, _, (candidate_shape made).1⟩

/-- A site has no rows for closures that take fewer arguments than it passes. -/
theorem row_size {r : List Instruction × List Instruction} (mem : r ∈ kindRows ctx d x rk ac aks)
    (test : r.1 = rowTest x f arity fixed) : fixed + aks.size ≤ arity := by
  obtain ⟨target, known, params, n, found, made⟩ := kindRows_row mem
  have same := (candidate_shape made).1.symm.trans test
  simp only [rowTest, List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
    RuntimeOp.closureMatches.injEq, true_and, and_true] at same
  obtain ⟨name, count, rfl⟩ := same
  unfold compileClosureCandidateAt at made
  simp only [bind, Option.bind] at made
  split at made
  · cases made
  rename_i few
  simp only [ge_iff_le, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or] at few
  omega

/-- **The row of an exact application.** -/
theorem row_exact {r : List Instruction × List Instruction} (mem : r ∈ kindRows ctx d x rk ac aks)
    (test : r.1 = rowTest x f arity fixed) (size : fixed + aks.size = arity) :
    ∃ target ∈ ctx.closureTargets, ∃ params output, target.name = f ∧
      declarationParameterKinds? ctx.program target = some params ∧ params.size = arity ∧
      kindsLeanCompatible aks (params.extract fixed arity) = true ∧
      effectiveDeclarationResultKind? target = some output ∧ output.leanCompatible rk = true ∧
      r.2 = compileFixedClosureFields x target arity fixed params ++ ac ++
        [.call (.declaration target.name), .localSet d.fvarId] := by
  obtain ⟨target, known, params, n, found, made⟩ := kindRows_row mem
  have same := (candidate_shape made).1.symm.trans test
  simp only [rowTest, List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
    RuntimeOp.closureMatches.injEq, true_and, and_true] at same
  obtain ⟨name, count, rfl⟩ := same
  unfold compileClosureCandidateAt at made
  simp only [bind, Option.bind] at made
  split at made
  · cases made
  split at made
  · cases made
  rename_i fit
  split at made
  · rename_i less
    exact absurd less (by omega)
  · split at made
    · cases made
    rename_i output result
    dsimp only at made
    split at made
    · cases made
    rename_i compat
    refine ⟨target, known, params, output, name, found, count, ?_, result, by simpa using compat, ?_⟩
    · rw [size] at fit
      simpa using fit
    · cases made
      rw [count]

/-- **The row of an application with too few arguments.** It packs the kinds of the parameters. -/
theorem row_under {r : List Instruction × List Instruction} (mem : r ∈ kindRows ctx d x rk ac aks)
    (test : r.1 = rowTest x f arity fixed) (size : fixed + aks.size < arity) :
    ∃ target ∈ ctx.closureTargets, ∃ params, target.name = f ∧
      declarationParameterKinds? ctx.program target = some params ∧ params.size = arity ∧
      r.2 = compileFixedClosureFields x target arity fixed params ++ ac ++
        [.call (.runtime (.partialApply target.name arity (fixed + aks.size) (params.extract 0 (fixed + aks.size)) rk)),
          .localSet d.fvarId] := by
  obtain ⟨target, known, params, n, found, made⟩ := kindRows_row mem
  have same := (candidate_shape made).1.symm.trans test
  simp only [rowTest, List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
    RuntimeOp.closureMatches.injEq, true_and, and_true] at same
  obtain ⟨name, count, rfl⟩ := same
  subst count
  refine ⟨target, known, params, name, found, rfl, ?_⟩
  unfold compileClosureCandidateAt at made
  simp only [bind, Option.bind, ite_eq_left size] at made
  repeat' split at made
  all_goals first
    | (cases made; done)
    | (cases made; rfl)

/-! ## Validation -/

theorem simple_some : ∀ (code : List Instruction) (_ : ∀ i ∈ code, i.hasSimpleFallthrough) (s : OperandStack)
    (flow : Flow), checkInstructions vctx (some s) code = .ok flow → ∃ t, flow.fallthrough = some t := by
  intro code
  induction code with
  | nil =>
    intro _ s flow ok
    simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at ok
    subst flow
    exact ⟨s, rfl⟩
  | cons i code ih =>
    intro simple s flow ok
    obtain ⟨f1, f2, first, rest, rfl⟩ := checkInstructions_cons_ok ok
    obtain ⟨t, eq⟩ := Option.isSome_iff_exists.mp
      (checkInstruction_fallthrough_some_of_simple vctx s i (simple i (by simp)) f1 first)
    rw [eq] at rest
    exact ih (fun j mem => simple j (by simp [mem])) t f2 rest

theorem candidate_simple {target : LCNF.Decl .impure} {params : Array AbiKind}
    {r : List Instruction × List Instruction} (args : ∀ i ∈ ac, i.hasSimpleFallthrough)
    (made : compileClosureCandidateAt d.fvarId x rk ac aks target params fixed = some r) :
    ∀ i ∈ r.2, i.hasSimpleFallthrough := by
  obtain ⟨_, callee, shape⟩ := candidate_shape made
  rw [shape]
  intro i mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp mem
      unfold compileFixedClosureField at mem
      split at mem
      · simp only [List.mem_singleton] at mem; subst mem; trivial
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> trivial
      · cases mem
    · exact args i mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial

private theorem test_stack {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {checkLabels : List LabelTarget}
    {n k : Nat} {g : Name} {flow : Flow}
    (ok : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) (rowTest x g n k) = .ok flow) :
    ∃ out, flow.fallthrough = some [out] ∧ popKinds (fnCheckContextWithLabels source fn checkLabels).function.name
      [out] [.uint32] = .ok [] := by
  obtain ⟨out, eq, rfl⟩ := checkInstructions_unary_runtime_push_labels
    (op := .closureMatches g n k) (p := .tobject) (kRes := .uint32) rfl [] flow ok
  exact ⟨_, eq, rfl⟩

/-- **The validator has checked every row**, and the code for the case that no row matches. The code after the rows
starts with the empty stack. -/
theorem rows_checked {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {checkLabels : List LabelTarget}
    {last : List Instruction} :
    ∀ (rows : List (List Instruction × List Instruction)) (_ : ∀ r ∈ rows, ∃ g n k, r.1 = rowTest x g n k)
      (_ : ∀ r ∈ rows, ∀ i ∈ r.2, i.hasSimpleFallthrough) (flow : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
        (compileClosureCandidateChainFrom last rows) = .ok flow →
      (∀ r ∈ rows, ∃ inner, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) r.2 =
        .ok inner) ∧ (rows ≠ [] → flow.fallthrough = some []) ∧
      ∃ inner, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) last = .ok inner := by
  intro rows
  induction rows with
  | nil => intro _ _ flow ok; exact ⟨by simp, by simp, _, ok⟩
  | cons r rows ih =>
    intro shaped simple flow ok
    obtain ⟨g, n, k, test⟩ := shaped r (by simp)
    have chain : compileClosureCandidateChainFrom last (r :: rows) =
        rowTest x g n k ++ [.ifElse r.2 (compileClosureCandidateChainFrom last rows)] := by
      simp only [compileClosureCandidateChainFrom, List.foldr_cons, test]
    rw [chain, checkInstructions_append] at ok
    obtain ⟨f1, first, ok⟩ := bind_success ok
    obtain ⟨f2, second, ok⟩ := bind_success ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst flow
    obtain ⟨out, eq, pop⟩ := test_stack first
    rw [eq] at second
    obtain ⟨f3, f4, branch, done, rfl⟩ := checkInstructions_cons_ok second
    simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at done
    subst f4
    simp only [checkInstruction, Option.mapM, pop, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at branch
    cases yes : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) r.2 with
    | error => simp [yes] at branch
    | ok thenFlow =>
      cases no : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
          (compileClosureCandidateChainFrom last rows) with
      | error => simp [yes, no] at branch
      | ok elseFlow =>
        obtain ⟨t, reach⟩ := simple_some r.2 (simple r (by simp)) [] thenFlow yes
        obtain ⟨later, _, final⟩ :=
          ih (fun r mem => shaped r (by simp [mem])) (fun r mem => simple r (by simp [mem])) elseFlow no
        refine ⟨fun r' mem => ?_, fun _ => ?_, final⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨_, yes⟩
          · exact later r' mem
        · simp only [yes, no, reach] at branch
          have merged : ∃ u, mergeFallthrough (fnCheckContextWithLabels source fn checkLabels).function.name (some t)
              elseFlow.fallthrough = .ok (some u) := by
            cases other : elseFlow.fallthrough with
            | none => exact ⟨t, rfl⟩
            | some u =>
              refine ⟨t, ?_⟩
              rw [other] at branch
              cases same : stackEquivalent t u with
              | true => simp [mergeFallthrough, same, pure, Except.pure]
              | false =>
                simp [mergeFallthrough, same, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at branch
          obtain ⟨u, merged⟩ := merged
          simp only [merged] at branch
          cases same : stackEquivalent u [] with
          | false => simp [same, throw, throwThe, MonadExceptOf.throw] at branch
          | true =>
            simp [same] at branch
            subst f3
            have : u = [] := by
              simp only [stackEquivalent, stackMatches, Bool.and_eq_true, beq_iff_eq] at same
              exact List.length_eq_zero_iff.mp same.1.1
            simp [this]

/-- The result of the call at the end of a row fits the slot. -/
theorem row_result {before : List Instruction} {callee : CallTarget} {flow : Flow} {sig : Signature} {out : AbiKind}
    (simple : ∀ i ∈ before, i.hasSimpleFallthrough)
    (known : vctx.callSignature? callee = some sig) (results : sig.results = #[out])
    (ok : checkInstructions vctx (some []) (before ++ [.call callee, .localSet y]) = .ok flow) :
    ∃ ky, vctx.localKind? y = some ky ∧ out.leanCompatible ky = true := by
  rw [checkInstructions_append] at ok
  obtain ⟨f1, first, ok⟩ := bind_success ok
  obtain ⟨f2, second, _⟩ := bind_success ok
  obtain ⟨t, reach⟩ := simple_some before simple [] f1 first
  rw [reach, show ([.call callee, .localSet y] : List Instruction) = [.call callee] ++ [.localSet y] from rfl,
    checkInstructions_append] at second
  obtain ⟨f3, call, second⟩ := bind_success second
  obtain ⟨f4, set, _⟩ := bind_success second
  rw [(checkInstructions_call_exact_result_labels known results call).1] at set
  obtain ⟨f5, _, set, _, _⟩ := checkInstructions_cons_ok set
  rw [symbolicValidatorLocalSet] at set
  cases slot : vctx.localKind? y with
  | none => simp [slot] at set
  | some ky =>
    refine ⟨ky, rfl, ?_⟩
    generalize t.take (t.length - sig.params.size) = u at set
    by_cases fit : out.leanCompatible ky = true
    · exact fit
    · simp [slot, popKinds, stackMatches, fit, Option.mapM, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        Functor.map, Except.map] at set

/-- The row of a validated site calls a runtime function that the module knows. -/
theorem row_runtime {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : List LabelTarget}
    {before : List Instruction} {op : RuntimeOp} {flow : Flow} (simple : ∀ i ∈ before, i.hasSimpleFallthrough)
    (ok : checkInstructions (fnCheckContextWithLabels source fn labels) (some [])
      (before ++ [.call (.runtime op), .localSet y]) = .ok flow) :
    (fnCheckContextWithLabels source fn labels).callSignature? (.runtime op) = some op.signature := by
  rw [checkInstructions_append] at ok
  obtain ⟨f1, first, ok⟩ := bind_success ok
  obtain ⟨f2, second, _⟩ := bind_success ok
  obtain ⟨t, reach⟩ := simple_some before simple [] f1 first
  rw [reach, show ([.call (.runtime op), .localSet y] : List Instruction) = [.call (.runtime op)] ++ [.localSet y]
    from rfl, checkInstructions_append] at second
  obtain ⟨f3, call, _⟩ := bind_success second
  exact checkInstructions_runtimeCall_sig_labels call

end FirTalos.HostedSteps
