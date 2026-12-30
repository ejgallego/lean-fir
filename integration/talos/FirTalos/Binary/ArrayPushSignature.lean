import Fir.Compiler.ArrayWrites

/-! The declaration checked by both the private host and the linked helper. -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayWrite

open Lean Fir.LeanIR Fir.Compiler

/-- Exact Lean 4.37.1 signature for `Array.push`: `(α : .erased, xs : .object (owned), v : .tobject (owned)) → .object`. -/
def ArrayPushTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``Array.push ∧
  ∃ d attr p0 p1 p2,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1, p2] ∧
    ImpureType.ofExpr? p0.type = some .erased ∧
    ImpureType.ofExpr? p1.type = some .object ∧ p1.borrow = false ∧
    ImpureType.ofExpr? p2.type = some .tobject ∧ p2.borrow = false ∧
    ImpureType.ofExpr? d.type = some .object

end FirTalos.Linking.Joint.ArrayWrite
