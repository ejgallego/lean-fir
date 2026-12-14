import Fir.Wasm.WellFormed
import FirBlueprint.Targets.RcFlowTail

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A partial application followed by an arbitrary checked RC prefix and a
saturated call to that closure passes `closureFlowSafeCode` from the empty
shape environment. -/
theorem projection_flow
    {program : Fir.LeanIR.ImpureProgram}
    {target : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : program.findDecl? target.name = some target)
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    (saturated : fixed.size + args.size = target.params.size) :
    closureFlowSafeCode program []
      (.let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId)))) = true := by
  have argsPos : 0 < args.size := by
    cases hSize : args.size with
    | zero =>
        simp [Array.isEmpty, hSize] at nonempty
    | succ n =>
        exact Nat.succ_pos n
  have strict : fixed.size < target.params.size := by omega
  rw [closureFlowSafeCode_let]
  have papSafe : closureApplicationSafe [] pap.value = true := by
    simp [producer, closureApplicationSafe]
  have papShape :
      closureResultShape? program [] pap.value =
        some { function := target.name, arity := target.params.size, fixed := fixed.size } := by
    simp [producer, closureResultShape?, targetFound, strict]
  rw [papSafe, papShape, Bool.true_and, rcFlow_eq, closureFlowSafeCode_let,
    closureFlowSafeCode_return, Bool.and_true]
  simp [insertClosureShape, call, closureApplicationSafe, nonempty, findClosureShape?,
    saturated]

/-- Lift `projection_flow` to `closureFlowSafeProgram` for any program whose
coded declarations are either this projection entry body or a plain `.return`. -/
theorem projection_flow_program
    {program : Fir.LeanIR.ImpureProgram}
    {target : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : program.findDecl? target.name = some target)
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    (saturated : fixed.size + args.size = target.params.size)
    (bodies : ∀ d ∈ program.decls, ∀ code, d.value = .code code →
      code = .let pap (rcPrefix pap.fvarId steps (.let decl (.return decl.fvarId))) ∨
        ∃ id, code = .return id) :
    closureFlowSafeProgram program = true := by
  rw [closureFlowSafeProgram_iff]
  intro d member
  cases hVal : d.value with
  | extern _ => rfl
  | code code =>
      rcases bodies d member code hVal with rfl | ⟨id, rfl⟩
      · exact projection_flow producer targetFound call nonempty saturated
      · exact closureFlowSafeCode_return program [] id

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
