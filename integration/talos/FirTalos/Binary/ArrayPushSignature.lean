module

public import Fir.Compiler.ArrayWrites
public import Fir.Compiler.PrimitiveSignatures

/-!
# One declaration for the hosted and linked Array.push

The erased type has no reference to consume. Keep its actual borrow bit in
the checked row. Both runtime arguments must transfer ownership.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayWrite

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.PrimitiveSignatures

def pushRow (erasedBorrow : Bool) : Row :=
  ⟨``Array.push, [(.erased, erasedBorrow), (.object, false), (.tobject, false)], .object⟩

def ArrayPushTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``Array.push ∧ ∃ erasedBorrow, Declared m (pushRow erasedBorrow)

/-- The hosted operation reads the checked source parameters. The linker
uses the ABI of the very same row. -/
theorem ArrayPushTyped.params {m : Spec.Module} {n : Name} (sig : ArrayPushTyped m n) :
  ∃ d attr p0 p1 p2,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1, p2] ∧
    ImpureType.ofExpr? p0.type = some .erased ∧
    ImpureType.ofExpr? p1.type = some .object ∧ p1.borrow = false ∧
    ImpureType.ofExpr? p2.type = some .tobject ∧ p2.borrow = false ∧
    ImpureType.ofExpr? d.type = some .object := by
  obtain ⟨rfl, erasedBorrow, d, attr, found, ext, ordinary, _, checked, result⟩ := sig
  rcases eq : d.params with ⟨ps⟩
  rw [eq] at checked
  simp [Spec.RC.signature, Row.expected, pushRow, List.map_eq_cons_iff] at checked
  obtain ⟨p0, _, rfl, ⟨t0, _⟩, p1, _, rfl, ⟨t1, b1⟩, p2, rfl, t2, b2⟩ := checked
  exact ⟨d, attr, p0, p1, p2, found, ext, ordinary, eq, t0, t1, b1, t2, b2, result⟩

end FirTalos.Linking.Joint.ArrayWrite
