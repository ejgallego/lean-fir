module

public import Fir.Wasm.Lower
meta import Fir.Wasm.Lower
meta import Fir.Wasm.ABI

/-!
Pointwise call replacement for the resident linker. Declaration calls may
change their name. Runtime calls either acquire a helper or stay runtime
calls. One traversal owns the control flow, including loops and both arms
of conditionals. Sequence expansion and tail-position rewrites stay separate.
-/

@[expose] public section
set_option autoImplicit false
namespace Fir.Wasm
open Lean

/-- Rewrite each original call once. A newly resolved runtime call keeps the
helper name, even if `rename` would change an existing call to that helper. -/
def Instruction.mapCalls (rename : Name → Name) (resolve : RuntimeOp → Option Name) :
    Instruction → Instruction
  | .call (.declaration n) => .call (.declaration (rename n))
  | .call (.runtime op) =>
      match resolve op with
      | some n => .call (.declaration n)
      | none => .call (.runtime op)
  | .block label body => .block label (body.map (mapCalls rename resolve))
  | .loop label body => .loop label (body.map (mapCalls rename resolve))
  | .ifElse yes no =>
      .ifElse (yes.map (mapCalls rename resolve)) (no.map (mapCalls rename resolve))
  | other => other
termination_by i => sizeOf i

/-- An empty substitution changes no instruction, including nested code. -/
theorem Instruction.mapCalls_eq_self {rename : Name → Name} {resolve : RuntimeOp → Option Name}
    (names : ∀ n, rename n = n) (ops : ∀ op, resolve op = none) (i : Instruction) :
    i.mapCalls rename resolve = i := by
  induction i using Instruction.rec
    (motive_2 := fun code => code.map (mapCalls rename resolve) = code)
  case call t => cases t <;> simp [mapCalls, names, ops]
  case nil => rfl
  case cons => simp_all
  all_goals simp_all [mapCalls]

/-- The same law applies to complete function bodies. -/
theorem Instruction.mapCalls_list_eq_self {rename : Name → Name} {resolve : RuntimeOp → Option Name}
    (names : ∀ n, rename n = n) (ops : ∀ op, resolve op = none) (body : List Instruction) :
    body.map (Instruction.mapCalls rename resolve) = body := by
  rw [show Instruction.mapCalls rename resolve = id from funext (mapCalls_eq_self names ops)]
  exact List.map_id _

/-- A table resolves the first matching call. The proof exposes the entry
so placement arguments can recover both the operation and its helper. -/
theorem Instruction.mapCalls_table (pairs : List (RuntimeOp × Name)) (op : RuntimeOp) :
    Instruction.mapCalls id (fun o => (pairs.find? (·.1 == o)).map Prod.snd)
      (.call (.runtime op)) =
    match pairs.find? (·.1 == op) with
    | some (_, n) => .call (.declaration n)
    | none => .call (.runtime op) := by
  rw [mapCalls]
  cases pairs.find? (·.1 == op) <;> rfl

-- Watch both arms, source order, unresolved calls and a helper name that
-- coincides with a declaration being renamed.
private def nestedCalls : Instruction :=
  .block ⟨`outer⟩ [.call (.declaration `keep), .loop ⟨`inner⟩ [
    .ifElse [.call (.runtime .getTag), .call (.declaration `old)]
      [.call (.declaration `old), .call (.runtime .isShared), .call (.runtime .getTag)],
    .i32Eqz]]

private def expectedCalls : Instruction :=
  .block ⟨`outer⟩ [.call (.declaration `keep), .loop ⟨`inner⟩ [
    .ifElse [.call (.declaration `old), .call (.declaration `new)]
      [.call (.declaration `new), .call (.runtime .isShared), .call (.declaration `old)],
    .i32Eqz]]

#guard nestedCalls.mapCalls (fun n => if n == `old then `new else n)
  (fun op => if op == .getTag then some `old else none) == expectedCalls

end Fir.Wasm
