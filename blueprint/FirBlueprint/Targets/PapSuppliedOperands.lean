import FirBlueprint.Targets.EvaluatedArguments
import FirBlueprint.Targets.PapCallbackEntry
import FirBlueprint.Targets.PapOperandTyping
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
    (evaluated : List.Forall₂ (fun a v => evalArg env a = .ok v) args vs)
    (reads : ∀ id, .fvar id ∈ args →
      lookup env id = some (.object (.heap loc)) ∧ findFVar? (functionBindings sf) id = some dst) :
    BoxOperands dst loc xs vs := by
  induction aligned generalizing vs with
  | nil => cases evaluated; exact .nil
  | cons first _ ih =>
    obtain ⟨v, tail, head, rest, rfl⟩ := List.forall₂_cons_left_iff.mp evaluated
    have done := ih rest (fun id mem => reads id (List.mem_cons_of_mem _ mem))
    cases first with
    | erased =>
      cases head
      exact .erased done
    | @fvar id j assigned =>
      obtain ⟨hit, slot⟩ := reads id (by simp)
      simp [evalArg, hit] at head
      subst v
      cases Option.some.inj (assigned.symm.trans slot)
      exact .fresh done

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
  apply identifyReads aligned (evaluatedArguments site.argumentsEvaluated)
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
