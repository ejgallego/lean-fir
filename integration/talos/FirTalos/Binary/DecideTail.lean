module

public import Fir.Wasm.Emit.TailCall
public import FirTalos.Binary.DecideNames

/-!
# Evaluating the search for self tail calls

`containsDirectSelfTailCall` compares names with `==`, which a module cannot
evaluate. `selfTail nameEq` is the same search with a visible comparison.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.DecideNames
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit.TailCall

mutual

/-- `containsDirectSelfTailCall` for a given comparison of names. -/
def selfTail (same : Name → Name → Bool) (function : Function) : List Instruction → Bool
  | [.call (.declaration callee), .ret] => same callee function.name
  | [.call (.declaration callee), .localSet result, .localGet returned, .ret] =>
      same callee function.name && Fir.Wasm.Emit.TailCall.sameFVar result returned && function.results.size == 1
  | instruction :: rest => selfTailOne same function instruction || selfTail same function rest
  | [] => false
termination_by structural instructions => instructions

def selfTailOne (same : Name → Name → Bool) (function : Function) : Instruction → Bool
  | .block _ body | .loop _ body => selfTail same function body
  | .ifElse thenBody elseBody => selfTail same function thenBody || selfTail same function elseBody
  | _ => false
termination_by structural instruction => instruction

end

mutual

theorem containsDirectSelfTailCall_eq (function : Function) : (code : List Instruction) →
    containsDirectSelfTailCall function code = selfTail nameEq function code
  | [] => by rw [containsDirectSelfTailCall, selfTail]
  | first :: rest => by
      have head := instructionContainsDirectSelfTailCall_eq function first
      have tail := containsDirectSelfTailCall_eq function rest
      unfold containsDirectSelfTailCall selfTail
      split
      · rename_i eq; cases eq; rw [name_beq_eq]
      · rename_i eq; cases eq; rw [name_beq_eq]
      · rename_i eq; cases eq; rw [head, tail]; split <;> simp_all
      · contradiction

theorem instructionContainsDirectSelfTailCall_eq (function : Function) :
    (instruction : Instruction) →
    instructionContainsDirectSelfTailCall function instruction =
      selfTailOne nameEq function instruction := fun instruction => by
  cases instruction with
  | block _ body =>
    rw [instructionContainsDirectSelfTailCall, selfTailOne, containsDirectSelfTailCall_eq function body]
  | loop _ body =>
    rw [instructionContainsDirectSelfTailCall, selfTailOne, containsDirectSelfTailCall_eq function body]
  | ifElse thenBody elseBody =>
    rw [instructionContainsDirectSelfTailCall, selfTailOne,
      containsDirectSelfTailCall_eq function thenBody, containsDirectSelfTailCall_eq function elseBody]
  | _ => rfl

end

/-- Whether two calls may have the same target. Runtime operations are not told apart. -/
def sameTarget : CallTarget → CallTarget → Bool
  | .declaration a, .declaration b => nameEq a b
  | .runtime _, .runtime _ => true
  | _, _ => false

theorem ne_of_sameTarget {a b : CallTarget} (apart : sameTarget a b = false) : a ≠ b := by
  rintro rfl
  cases a with
  | declaration name =>
    rw [sameTarget, nameEq_iff.mpr rfl] at apart
    cases apart
  | runtime => cases apart

/-- Decides that closed code has no direct self tail call. -/
macro "decide_tail" : tactic => `(tactic| (
  simp only [containsDirectSelfTailCall_eq]; decide +kernel))

end FirTalos.Binary.DecideNames
