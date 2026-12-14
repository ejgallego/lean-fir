import Fir.LeanIR.Runtime
import Fir.LeanIR.Interpreter

/-! Multi-step source execution of a prefix of checked nonpersistent `.inc`
instructions on a live nonpersistent heap cell. -/

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Prefix a continuation with a list of checked, nonpersistent `.inc`
instructions on the same variable `x`. -/
def rcIncPrefix (x : FVarId) (amounts : List Nat) (tail : LCNF.Code .impure) :
    LCNF.Code .impure :=
  amounts.foldr (fun amount rest => .inc x amount true false rest) tail

private theorem incLocation_of_live_nonpersistent
    {runtime : RuntimeState} {l : Location} {c : HeapCell} {amount : Nat}
    (hCell : findCell? runtime.heap l = some c)
    (hLive : c.live = true)
    (hNonPersistent : c.persistent = false) :
    ∃ after,
      incLocation runtime l amount = .ok after ∧
      findCell? after.heap l = some { c with rc := c.rc + amount } ∧
      (∀ y, y ≠ l → findCell? after.heap y = findCell? runtime.heap y) ∧
      after.heap.length = runtime.heap.length ∧
      after.nextLocation = runtime.nextLocation ∧
      after.globals = runtime.globals ∧
      after.world = runtime.world ∧
      after.trace = runtime.trace := by
  obtain ⟨after, hSet, hTarget, hFrame, hLen, hNext, hGlobals, hWorld, hTrace⟩ :=
    setCell_spec_of_find runtime l c { c with rc := c.rc + amount } hCell
  refine ⟨after, ?_, hTarget, hFrame, hLen, hNext, hGlobals, hWorld, hTrace⟩
  unfold incLocation getLiveCell
  simp only [hCell, hLive, ↓reduceIte, Bind.bind, Except.bind, hNonPersistent, Bool.false_eq_true]
  simpa [hLive, hNonPersistent] using hSet

private theorem executeStep_inc_of_live_nonpersistent
    (externals : ExternalImpl) (program : ImpureProgram) (env : Env)
    (joins : JoinEnv) (frames : List Frame) (runtime after : RuntimeState)
    (x : FVarId) (l : Location) (amount : Nat) (continuation : LCNF.Code .impure)
    (hLookup : lookup env x = some (.object (.heap l)))
    (hInc : incLocation runtime l amount = .ok after) :
    executeStep externals
      { program, control := .code (.inc x amount true false continuation),
        env, joins, frames, runtime } =
      .next
        { program, control := .code continuation,
          env, joins, frames, runtime := after } := by
  simp [executeStep, coreStep, lookupValue, hLookup, incValue, hInc]

/-- Exact-step execution of `rcIncPrefix` on a live nonpersistent heap cell,
preserving the rest of the heap and all non-heap runtime state for arbitrary
join environments, call frames, and external implementations. -/
theorem incPrefix_steps
    (program : ImpureProgram) (env : Env) (joins : JoinEnv) (frames : List Frame)
    (runtime : RuntimeState) (x : FVarId) (l : Location) (c : HeapCell)
    (amounts : List Nat) (k : LCNF.Code .impure)
    (hLookup : lookup env x = some (.object (.heap l)))
    (hCell : findCell? runtime.heap l = some c)
    (hLive : c.live = true)
    (hNonPersistent : c.persistent = false) :
    ∃ after,
      (∀ externals,
        ExecSteps externals amounts.length
          { program, control := .code (rcIncPrefix x amounts k), env, joins, frames, runtime }
          { program, control := .code k, env, joins, frames, runtime := after }) ∧
      findCell? after.heap l = some { c with rc := c.rc + amounts.sum } ∧
      after.heap.length = runtime.heap.length ∧
      after.nextLocation = runtime.nextLocation ∧
      after.globals = runtime.globals ∧
      after.world = runtime.world ∧
      after.trace = runtime.trace ∧
      ∀ y, y ≠ l → findCell? after.heap y = findCell? runtime.heap y := by
  induction amounts generalizing runtime c with
  | nil =>
    refine ⟨runtime, fun externals => .refl _, ?_, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simpa [List.sum_nil] using hCell
  | cons amount rest ih =>
    obtain ⟨mid, hInc, hMidCell, hMidFrame, hMidLen, hMidNext, hMidGlobals, hMidWorld, hMidTrace⟩ :=
      incLocation_of_live_nonpersistent (amount := amount) hCell hLive hNonPersistent
    obtain ⟨after, hSteps, hAfterCell, hAfterLen, hAfterNext, hAfterGlobals, hAfterWorld,
        hAfterTrace, hAfterFrame⟩ :=
      ih mid { c with rc := c.rc + amount } hMidCell hLive hNonPersistent
    refine ⟨after, ?_, ?_, hAfterLen.trans hMidLen, hAfterNext.trans hMidNext,
      hAfterGlobals.trans hMidGlobals, hAfterWorld.trans hMidWorld,
      hAfterTrace.trans hMidTrace, fun y hy => (hAfterFrame y hy).trans (hMidFrame y hy)⟩
    · intro externals
      have hHead := executeStep_inc_of_live_nonpersistent externals program env joins frames
        runtime mid x l amount (rcIncPrefix x rest k) hLookup hInc
      exact .step hHead (hSteps externals)
    · simpa [List.sum_cons, Nat.add_assoc] using hAfterCell

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
