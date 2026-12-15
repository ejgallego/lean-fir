import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirBlueprint.Targets.PairNumericCheck

/-! Physical Wasm validation lemmas for the parametric pair-program projection
function `projectionFunc first`, matching the first function of `physicalModule`
for arbitrary `m : _root_.Wasm.Module` and `first : Bool`. -/

set_option autoImplicit false

open private PhysicalRef PhysicalRef.get PhysicalRef.ret from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- The physical Wasm projection function from `physicalModule`, selecting
either parameter `0` (`first = true`) or parameter `1` (`first = false`). -/
abbrev projectionFunc (first : Bool) : _root_.Wasm.Function :=
  { params := [.i32, .i32]
    locals := []
    results := [.i32]
    body := [.localGet (if first then 0 else 1), .ret] }

private theorem projectionFunc_allInstrs (first : Bool) :
    (projectionFunc first).body.allInstrs =
      [.localGet (if first then 0 else 1), .ret] := by
  cases first <;> rw [_root_.Wasm.Program.allInstrs.eq_def] <;> rfl

/-- Every instruction in `(projectionFunc first).body.allInstrs` satisfies the
core physical-reference predicate `PhysicalRef m 2` for any `m`. -/
theorem projectionFunc_physicalRefs (m : _root_.Wasm.Module) (first : Bool) :
    ∀ x ∈ (projectionFunc first).body.allInstrs, PhysicalRef m 2 x := by
  rw [projectionFunc_allInstrs]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact PhysicalRef.get (by cases first <;> simp)
  · exact PhysicalRef.ret

/-- Branch-depth validation succeeds on `(projectionFunc first).body`. -/
theorem projectionFunc_checkBranchDepth (first : Bool) :
    _root_.Wasm.Program.checkBranchDepth 0 (projectionFunc first).body = .ok () := by
  cases first <;> rw [_root_.Wasm.Program.checkBranchDepth.eq_def] <;> rfl

/-- Exact operand-stack type checking on `(projectionFunc first).body` succeeds
with a concrete `some` post-state (never via the `.ok none` unsupported-instruction
fallback) for any `m : _root_.Wasm.Module`. -/
theorem projectionFunc_checkTypes (m : _root_.Wasm.Module) (first : Bool) :
    _root_.Wasm.Program.checkTypes m
      ((projectionFunc first).params ++ (projectionFunc first).locals)
      (projectionFunc first).results
      [((projectionFunc first).results.length, some (projectionFunc first).results)]
      (projectionFunc first).body
      { stack := [], initialized := List.range (projectionFunc first).params.length } =
    .ok (some { stack := []
                unreachable := true
                transfers := [0]
                initialized := [0, 1] }) := by
  cases first <;>
    simp [_root_.Wasm.Program.checkTypes, _root_.Wasm.ValueType.isDefaultable,
      _root_.Wasm.CheckState.applySig, _root_.Wasm.CheckState.popExpected,
      _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
      Bind.bind, Except.bind, pure, Except.pure] <;>
    rfl

/-- Straight-line function validation succeeds on `projectionFunc first` for any
`m : _root_.Wasm.Module`. -/
theorem projectionFunc_checkFuncStraight (m : _root_.Wasm.Module) (first : Bool) :
    m.checkFuncStraight (projectionFunc first) = .ok () := by
  unfold _root_.Wasm.Module.checkFuncStraight
  dsimp only
  rw [projectionFunc_checkTypes]
  simp [_root_.Wasm.CheckState.requireArity, _root_.Wasm.checkedCompat,
    Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
