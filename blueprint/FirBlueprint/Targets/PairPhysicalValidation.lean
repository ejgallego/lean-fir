import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirBlueprint.Targets.PairNumericCheck

/-! Physical `Wasm.Module.validate` assembly for `q.physicalModule b`,
discharging the structural validation loop from interface, instruction
reference, branch-depth, and straight-line type checks. -/

set_option autoImplicit false

open private PhysicalRef forIn_ok from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Validation reduces to the checks on functions and their interface
when there are no other module components to validate. -/
private theorem validate_function_module (m : _root_.Wasm.Module)
    (tables : m.tables = []) (memory : m.memory = none) (elements : m.elements = [])
    (globals : m.globals = []) (types : m.gcTypes = [])
    (dataFree : m.dataWithoutMemory = false) :
    m.checkInterface = .ok () →
    (∀ f ∈ m.funcs, ∀ x ∈ f.body.allInstrs,
      PhysicalRef m (f.params.length + f.locals.length) x) →
    (∀ f ∈ m.funcs, _root_.Wasm.Program.checkBranchDepth 0 f.body = .ok ()) →
    (∀ f ∈ m.funcs, m.checkFuncStraight f = .ok ()) →
    m.validate = .ok () := by
  intro hInterface hRefs hDepth hStraight
  simp only [_root_.Wasm.Module.validate, hInterface,
    tables, memory, elements, globals, types, dataFree,
    List.zipIdx_nil, List.forIn_nil, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn m.funcs PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply forIn_ok
      intro f hf
      conv_lhs =>
        pattern (forIn f.body.allInstrs PUnit.unit _ : Except String PUnit)
        tactic =>
          refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
          apply forIn_ok
          intro x hx
          have admissible := hRefs f hf x hx
          cases admissible
          all_goals
            try have outside := Nat.not_le.mpr (‹_ < _› : _ < f.params.length + f.locals.length)
          all_goals
            simp [_root_.Wasm.Instruction.gcTypeRefs,
              _root_.Wasm.Instruction.checkBulkMemoryRefs,
              _root_.Wasm.Instruction.checkTableSegmentRefs,
              _root_.Wasm.Instruction.checkGlobalRefs,
              _root_.Wasm.Instruction.checkLocalRefs,
              _root_.Wasm.Instruction.checkFunctionRefs,
              _root_.Wasm.Instruction.checkSimdImmediates,
              _root_.Wasm.Instruction.checkSelectAnnotation,
              _root_.Wasm.Instruction.isScalarMemoryAccess,
              _root_.Wasm.Instruction.isSimdMemoryAccess,
              pure, Except.pure, *]
  conv_lhs =>
    pattern (forIn m.funcs PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply forIn_ok
      intro f hf
      simp [hDepth f hf, hStraight f hf]

/-- Any physical module `q.physicalModule b` whose interface, instruction
references, branch depths, and straight-line function typing succeed passes
`_root_.Wasm.Module.validate`. -/
theorem physical_validate (q : Invocation) (b : _root_.Wasm.Program) :
    let m := q.physicalModule b
    m.checkInterface = .ok () →
    (∀ f ∈ m.funcs, ∀ x ∈ f.body.allInstrs,
      PhysicalRef m (f.params.length + f.locals.length) x) →
    (∀ f ∈ m.funcs, _root_.Wasm.Program.checkBranchDepth 0 f.body = .ok ()) →
    (∀ f ∈ m.funcs, m.checkFuncStraight f = .ok ()) →
    m.validate = .ok () := by
  exact validate_function_module (q.physicalModule b) rfl rfl rfl rfl rfl rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
