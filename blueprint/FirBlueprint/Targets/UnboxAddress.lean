import FirBlueprint.Targets.UnboxRoot

/-! Address safety for the entire (even unvalidated) structured core
of the generated unary reader. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

variable {kind : BoxedScalarKind} {sym : Fir.Wasm.Module}

theorem directFree {ctx fn labels facts decl tail tape}
    (lower : lowerSupported (program kind) = .ok sym)
    (ad : CodeAdaptedWithSuffix ctx sym fn labels (.let decl tail) tape)
    (supported : ReuseBudgetedDirectSupported ctx facts decl) :
    directLetAllocationCost decl = 0 := by
  obtain ⟨raw, _, _, _, compiled, adapted, _⟩ := ad.let_eq
  have unary : ∀ {op : RuntimeOp} (pre : List Instruction),
      compileLetValue ctx decl = .ok (pre ++ [.call (.runtime op)]) →
      op = .unbox kind.abiKind := by
    intro op pre eq
    rw [Except.ok.inj (compiled.symm.trans eq)] at adapted
    obtain ⟨_, _, _, call, _⟩ := instructions_append_call_eq adapted
    exact onlyUnbox lower call
  rcases supported with ((((((reuse | copy) | imm | usize | obj | scalar) | unbox | shared) |
    ctor) | box) | nat | str)
  · obtain ⟨id, info, upd, args, code, ks, k, _, eq, _, ty, token, arg, _⟩ := reuse
    cases unary (.localGet id :: code) (compileLetValue_reuse eq ty token arg)
  · cases copy; simp_all [directLetAllocationCost]
  · obtain ⟨_, _, eq, _, _, shape⟩ := imm
    cases shape <;> simp [directLetAllocationCost, eq]
  · cases usize; simp_all [directLetAllocationCost]
  · cases obj; simp_all [directLetAllocationCost]
  · cases scalar; simp_all [directLetAllocationCost]
  · exact (unboxSupported_empty ctx decl unbox).elim
  · cases shared; simp_all [directLetAllocationCost]
  · obtain ⟨_, _, code, _, _, eq, tag, ty, args, _⟩ := ctor
    cases unary code (compileLetValue_constructor eq tag ty args)
  · obtain ⟨id, _, _, eq, ty, _, op, ann, _⟩ := box
    cases unary [.localGet id] (compileLetValue_box eq ty op ann)
  · obtain ⟨_, eq, ty, _⟩ := nat
    cases unary [] (compileLetValue_naturalLiteral eq ty)
  · obtain ⟨_, eq, ty, _⟩ := str
    cases unary [] (compileLetValue_stringLiteral eq ty)

theorem addressSafe {target hosts}
    (lower : lowerSupported (program kind) = .ok sym) :
    ConcreteStructuredCurrentStepAddressSpaceSafety (program kind) sym target hosts rejectExternals := by
  constructor
  intro ctx fn labels er sr es ts ew w k ck facts need remaining env code ls tape source after state
    related step admitted
  cases admitted <;> try exact Nat.zero_le _
  case directLet supported =>
    rw [directFree lower related.focus.adapted supported]
    exact Nat.zero_le _
  case pureExternal supported =>
    rcases supported with h | h | h <;> cases h <;> contradiction

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry
