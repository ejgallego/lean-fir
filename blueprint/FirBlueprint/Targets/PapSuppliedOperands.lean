import FirBlueprint.Targets.PapCallbackEntry
import FirBlueprint.Targets.PapFuelArguments

/-!
# Supplied operands of a receiver

Identify the fresh location from the interval allocated by source lets.
Match each supplied instruction to its source argument using the actual
argument compiler and adapter.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- All non-erased operands are locally produced boxes, read at the
receiver's destination slot. This condition refers only to identifiers,
kinds and bindings. -/
def readsBoxInputs (extra : LocalKinds) (sf : Fir.Wasm.Function) (dst : Nat)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  args.all fun
    | .erased => true
    | .fvar id =>
      findLocalKind? extra id == some .object && findFVar? (functionBindings sf) id == some dst
    | .type _ h => nomatch h

private theorem identifyReads {sf : Fir.Wasm.Function} {dst : Nat} {loc : Location}
    {env : Env} {args : List (LCNF.Arg .impure)} {vs : List Value} {xs : Wasm.Program}
    (aligned : List.Forall₂ (TargetArgInstruction sf) args xs)
    (evaluated : args.mapM (evalArg env) = .ok vs)
    (reads : ∀ id, .fvar id ∈ args →
      lookup env id = some (.object (.heap loc)) ∧ findFVar? (functionBindings sf) id = some dst) :
    BoxOperands dst loc xs vs := by
  induction aligned generalizing vs with
  | nil =>
    have empty : vs = [] := by simpa [pure, Except.pure] using evaluated.symm
    exact empty.symm ▸ .nil
  | @cons a _ as _ first _ ih =>
    cases rest : as.mapM (evalArg env) with
    | error err =>
      cases head : evalArg env a <;> simp [List.mapM_cons, head, rest, Bind.bind, Except.bind] at evaluated
    | ok tail =>
      have done := ih rest (fun id mem => reads id (List.mem_cons_of_mem _ mem))
      cases first with
      | erased =>
        have eq : vs = .erased :: tail := by
          simpa [List.mapM_cons, evalArg, rest, Bind.bind, Except.bind, pure, Except.pure]
            using evaluated.symm
        exact eq.symm ▸ .erased done
      | @fvar id j assigned =>
        obtain ⟨hit, slot⟩ := reads id (by simp)
        have eq : vs = .object (.heap loc) :: tail := by
          simpa [List.mapM_cons, evalArg, hit, rest, Bind.bind, Except.bind, pure, Except.pure]
            using evaluated.symm
        have same := Option.some.inj (assigned.symm.trans slot)
        subst j
        exact eq.symm ▸ .fresh done

/-- A single allocation identifies every local source box. The positional
argument theorem then yields the exact sequence of fresh reads and zeros. -/
theorem readsBoxInputs.operands
    {extra : LocalKinds} {sf : Fir.Wasm.Function} {dst : Nat}
    {before ready : MachineState} {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure} {sm : Fir.Wasm.Module} {xs : Wasm.Program}
    (site : SaturatedClosureCallSite ctx decl ready.env)
    (steps : OperandSteps before ready extra)
    (count : ready.runtime.nextLocation = before.runtime.nextLocation + 1)
    (numeric : instructions sm sf [] site.argumentCode = .ok xs)
    (inputs : readsBoxInputs extra sf dst site.args = true) :
    BoxOperands dst before.runtime.nextLocation xs site.semanticArgs.toList := by
  have aligned := constructorArgs_target_forall₂
    (ConstructorArgsCompiled.ofCompileArgs site.argumentsCompiled) numeric
  have evaluated := site.argumentsEvaluated
  unfold evalArgs at evaluated
  rw [Array.mapM_eq_mapM_toList] at evaluated
  cases eq : site.args.toList.mapM (evalArg ready.env) with
  | error _ => simp [eq] at evaluated
  | ok vals =>
    have same : site.semanticArgs = vals.toArray := by simpa [eq] using evaluated.symm
    rw [same, List.toList_toArray]
    apply identifyReads aligned eq
    intro id mem
    unfold readsBoxInputs at inputs
    have both := Array.all_eq_true'.mp inputs (.fvar id) (by simpa using mem)
    simp only [Bool.and_eq_true, beq_iff_eq] at both
    obtain ⟨kind, slot⟩ := both
    obtain ⟨l, lo, hi, val⟩ := steps.object_range.2 id kind
    have fresh : l = before.runtime.nextLocation := Nat.le_antisymm
      (Nat.le_of_lt_succ (hi.trans_eq count)) lo
    exact ⟨fresh ▸ val, slot⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
