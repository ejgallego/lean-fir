module

public import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-!
# Physical kinds of a validated routed slot

Validation makes every initializer a nullary declaration with one result.
The cache layout theorem derives the two physical kinds at each initializer
index, and the global table places those cache kinds before resident globals.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.Wasm

/-- A validated initializer contributes an `i32` flag and its singleton
result kind at the corresponding physical global indices. -/
theorem slot_kinds {m : Fir.Wasm.Module} {name : Lean.Name} {slot : Nat}
    {kind : Fir.Wasm.AbiKind}
    (valid : validateModule m = .ok ())
    (atSlot : m.initializers[slot]? = some name)
    (sig : m.callSignature? (.declaration name) = some ⟨#[], #[kind]⟩) :
    m.globalKinds[2 * slot]? = some .uint32 ∧
      m.globalKinds[2 * slot + 1]? = some kind := by
  have signatures : FirTalos.Concrete.LazyCacheInitializerSignatures m := by
    intro declaration member
    exact Fir.Wasm.initializerResultKind_of_validateModule valid member
  obtain ⟨cacheKind, cacheSignature, flagKind, valueKind⟩ :=
    (FirTalos.Concrete.LazyCacheTableLayout.ofSignatures signatures).slot atSlot
  have cacheKindEq : cacheKind = kind := by
    apply Option.some.inj
    simpa [sig] using cacheSignature.symm
  constructor
  · change (m.cacheGlobalKinds ++ m.globals.map (·.kind))[2 * slot]? = some .uint32
    have cacheBound : 2 * slot < m.cacheGlobalKinds.size :=
      (Array.getElem?_eq_some_iff.mp flagKind).1
    rw [Array.getElem?_append_left cacheBound]
    exact flagKind
  · change (m.cacheGlobalKinds ++ m.globals.map (·.kind))[2 * slot + 1]? = some kind
    have cacheBound : 2 * slot + 1 < m.cacheGlobalKinds.size :=
      (Array.getElem?_eq_some_iff.mp valueKind).1
    rw [Array.getElem?_append_left cacheBound]
    simpa [cacheKindEq] using valueKind

end FirTalos.RoutedOps
