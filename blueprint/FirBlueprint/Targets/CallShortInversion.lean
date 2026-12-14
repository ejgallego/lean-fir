import Fir.LeanIR.Interpreter

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Fir.LeanIR.Impure

/-- Exact transition of `invokeDecl` in the under-saturated (`args.size < d.params.size`)
case: it allocates a fresh non-persistent closure cell at `s.runtime.nextLocation` and
yields its heap reference while leaving the rest of the machine state unchanged. -/
theorem invokeDecl_short_eq
    {s : MachineState} {name : Lean.Name} {args : Array Value}
    {d : Lean.Compiler.LCNF.Decl .impure}
    (hDecl : s.program.findDecl? name = some d)
    (hShort : args.size < d.params.size) :
    invokeDecl s name args =
      .next
        { s with
          runtime :=
            { s.runtime with
              heap :=
                (s.runtime.nextLocation,
                  { object := .closure name d.params.size args
                    rc := 1
                    persistent := false
                    live := true }) :: s.runtime.heap
              nextLocation := s.runtime.nextLocation + 1 }
          control := .yielded (.object (.heap s.runtime.nextLocation)) } := by
  simp [invokeDecl, hDecl, hShort, alloc, MachineState.withValue]

/-- Detailed postcondition of `invokeDecl` in the under-saturated case:
the returned value is the fresh heap closure at the pre-state `s.runtime.nextLocation`,
all other heap locations are preserved, and `program`, `env`, `joins`, `frames`,
`globals`, `world`, and `trace` are unchanged. -/
theorem invokeDecl_short_spec
    {s : MachineState} {name : Lean.Name} {args : Array Value}
    {d : Lean.Compiler.LCNF.Decl .impure}
    (hDecl : s.program.findDecl? name = some d)
    (hShort : args.size < d.params.size) :
    ∃ t,
      invokeDecl s name args = .next t ∧
      t.control = .yielded (.object (.heap s.runtime.nextLocation)) ∧
      findCell? t.runtime.heap s.runtime.nextLocation =
        some { object := .closure name d.params.size args
               rc := 1
               persistent := false
               live := true } ∧
      (∀ other, other ≠ s.runtime.nextLocation →
        findCell? t.runtime.heap other = findCell? s.runtime.heap other) ∧
      t.runtime.nextLocation = s.runtime.nextLocation + 1 ∧
      t.runtime.globals = s.runtime.globals ∧
      t.runtime.world = s.runtime.world ∧
      t.runtime.trace = s.runtime.trace ∧
      t.program = s.program ∧
      t.env = s.env ∧
      t.joins = s.joins ∧
      t.frames = s.frames := by
  refine ⟨_, invokeDecl_short_eq hDecl hShort, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [findCell?]
  · intro other hNe
    simp [findCell?, Ne.symm hNe]

/-- For an arbitrary machine state and declaration `d` at `name` (with no heap
well-formedness or `.code`-only assumption), `invokeDecl` steps to a `.yielded`
control state if and only if the call is strictly under-saturated. Note that
nullary global caching (`findGlobal?`) is handled in `coreStep`, not `invokeDecl`. -/
theorem invokeDecl_yielded_iff
    {s : MachineState} {name : Lean.Name} {args : Array Value}
    {d : Lean.Compiler.LCNF.Decl .impure}
    (hDecl : s.program.findDecl? name = some d) :
    (∃ t value, invokeDecl s name args = .next t ∧ t.control = .yielded value) ↔
      args.size < d.params.size := by
  constructor
  · rintro ⟨t, value, hStep, hCtrl⟩
    by_cases hShort : args.size < d.params.size
    · exact hShort
    · unfold invokeDecl at hStep
      rw [hDecl] at hStep
      simp only [hShort, ↓reduceIte] at hStep
      cases hBind : bindParams d.params (args.extract 0 d.params.size) with
      | error _ =>
          rw [hBind] at hStep
          cases hStep
      | ok _ =>
          rw [hBind] at hStep
          cases hVal : d.value with
          | code _ =>
              rw [hVal] at hStep
              cases hStep
              cases hCtrl
          | extern _ =>
              rw [hVal] at hStep
              cases hStep
  · intro hShort
    exact ⟨_, .object (.heap s.runtime.nextLocation), invokeDecl_short_eq hDecl hShort, rfl⟩

/-- Inversion of a `.yielded` transition from `invokeDecl`: derives under-saturation,
identifies the yielded value with the fresh closure at `s.runtime.nextLocation`,
exposes the exact heap cell and frame, and preserves `program`, `env`, `joins`, and
`frames`. -/
theorem invokeDecl_yielded_inv
    {s t : MachineState} {name : Lean.Name} {args : Array Value}
    {d : Lean.Compiler.LCNF.Decl .impure} {value : Value}
    (hDecl : s.program.findDecl? name = some d)
    (hStep : invokeDecl s name args = .next t)
    (hControl : t.control = .yielded value) :
    args.size < d.params.size ∧
    value = .object (.heap s.runtime.nextLocation) ∧
    findCell? t.runtime.heap s.runtime.nextLocation =
      some { object := .closure name d.params.size args
             rc := 1
             persistent := false
             live := true } ∧
    (∀ other, other ≠ s.runtime.nextLocation →
      findCell? t.runtime.heap other = findCell? s.runtime.heap other) ∧
    t.runtime.nextLocation = s.runtime.nextLocation + 1 ∧
    t.runtime.globals = s.runtime.globals ∧
    t.runtime.world = s.runtime.world ∧
    t.runtime.trace = s.runtime.trace ∧
    t.program = s.program ∧
    t.env = s.env ∧
    t.joins = s.joins ∧
    t.frames = s.frames := by
  have hShort : args.size < d.params.size :=
    (invokeDecl_yielded_iff hDecl).mp ⟨t, value, hStep, hControl⟩
  have hEq := invokeDecl_short_eq hDecl hShort
  rw [hEq] at hStep
  cases hStep
  cases hControl
  refine ⟨hShort, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [findCell?]
  · intro other hNe
    simp [findCell?, Ne.symm hNe]

/-- At the `coreStep` level for `.invokeName name args`, a `.yielded` step occurs
either on a nullary global cache hit (`args.isEmpty` and `findGlobal?` succeeds)
or on an under-saturated `invokeDecl`. -/
theorem coreStep_invokeName_yielded_iff
    {s : MachineState} {name : Lean.Name} {args : Array Value}
    {d : Lean.Compiler.LCNF.Decl .impure}
    (hControl : s.control = .invokeName name args)
    (hDecl : s.program.findDecl? name = some d) :
    (∃ t value, coreStep s = .next t ∧ t.control = .yielded value) ↔
      (args.isEmpty ∧ (findGlobal? s.runtime.globals name).isSome) ∨
        args.size < d.params.size := by
  unfold coreStep
  rw [hControl]
  by_cases hEmpty : args.isEmpty = true
  · simp only [hEmpty, ↓reduceIte, true_and]
    cases hGlob : findGlobal? s.runtime.globals name with
    | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_or]
        exact invokeDecl_yielded_iff hDecl
    | some val =>
        simp only [Option.isSome_some, true_or, iff_true]
        exact ⟨{ s with control := .yielded val }, val, rfl, rfl⟩
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte, false_and, false_or]
    exact invokeDecl_yielded_iff hDecl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
