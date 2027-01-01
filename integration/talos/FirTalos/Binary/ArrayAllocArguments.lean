module

public import Fir.LeanIR.Spec.Model
public import Fir.LeanIR.Spec.HeapWF
public import Fir.LeanIR.Spec.Ownership.Params

/-!
# Argument contract for `Array.mkEmpty` and `Array.emptyWithCapacity`

This module isolates the parser-level signature and argument admission facts
from the Talos linker theorem. It depends only on the source `Spec` model.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayAlloc

open Lean Lean.Compiler Fir.LeanIR

/-- Ownership predicate for the two clean `Array` allocation primitives. -/
def ArrayAllocOwn (n : Name) : Prop :=
  n = ``Array.mkEmpty ∨ n = ``Array.emptyWithCapacity

/-- Exact Lean 4.37.1 signature predicate for `Array.mkEmpty` and
`Array.emptyWithCapacity`: takes `(α : .erased, c : @& Nat)` and returns an
owned `.object` (`Array α`). -/
def ArrayAllocTyped (m : Spec.Module) (n : Name) : Prop :=
  ArrayAllocOwn n ∧
  ∃ d attr p0 p1,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1] ∧
    ImpureType.ofExpr? p0.type = some .erased ∧
    ImpureType.ofExpr? p1.type = some .tobject ∧
    p1.borrow = true ∧
    ImpureType.ofExpr? d.type = some .object

/-- Exact `Spec.argTypes` / strict erased-parameter hook for `Array.mkEmpty`
and `Array.emptyWithCapacity`. -/
def ArrayAllocNatArg : Prop :=
  ∀ {m : Spec.Module} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
      {v0 v1 : Spec.Value .bits32},
    ArrayAllocTyped m q.name → q.wellFormed m → q.publicIO = false → q.typed h = true →
    q.args = #[v0, v1] →
      v0.loc?.isNone = true ∧ Spec.ArgType.nat.admits h v1 = true

/-- The strict argument contract follows from typed private requests. `wellFormed`
binds both values against the exact declaration parameters, so the erased type
parameter is non-heap; `Request.typed` checks the Nat admission entry. -/
theorem arrayAllocNatArg : ArrayAllocNatArg := by
  intro m q h v0 v1 hDecl hWF hPrivate hTyped hArgs
  rcases hDecl with ⟨hOwn, d, attr, p0, p1, hFound, hExtern, hPanic, hParams,
    hP0Type, hP1Type, hP1Borrow, hResultType⟩
  rcases hWF with ⟨_, d', hFound', hExtern', hRequestParams, _, _hPublic,
    _, ⟨env, hBound⟩⟩
  have hSameDecl : d = d' := Option.some.inj (hFound.symm.trans hFound')
  subst d'
  have hParamsEq : q.params = #[p0, p1] := hRequestParams.trans hParams
  obtain ⟨_, hPairTyped⟩ := Spec.RC.bindParams_typed hBound
  have hP0Mem : (p0, v0) ∈ q.params.toList.zip q.args.toList := by
    rw [hParamsEq, hArgs]
    simp
  obtain ⟨ty, checked, hTypeEq, hChecked⟩ := hPairTyped (p0, v0) hP0Mem
  have hTyErased : ty = .erased := Option.some.inj (hTypeEq.symm.trans hP0Type)
  subst ty
  have hEraseGuard : v0.loc?.isNone && v0.matchesType .tobject = true := by
    have hType : (ImpureType.erased == ImpureType.erased ||
        ImpureType.erased == ImpureType.void) = true := by decide
    have hChecked' : (do
        Spec.ensure .fir (v0.loc?.isNone && v0.matchesType .tobject)
        pure (Spec.Value.erased : Spec.Value .bits32)) = .ok checked := by
      simpa only [Spec.checkedValue, hType, ite_true] using hChecked
    by_cases hCond : (v0.loc?.isNone && v0.matchesType .tobject) = true
    · exact hCond
    · have hFalse : (v0.loc?.isNone && v0.matchesType .tobject) = false := by
        cases hVal : (v0.loc?.isNone && v0.matchesType .tobject) <;> simp_all
      simp [Spec.ensure, hFalse, Functor.map, Except.map] at hChecked'
  have hArgTypes : Spec.argTypes .bits32 q.name = some [.any, .nat] := by
    rcases hOwn with hName | hName
    · rw [hName]
      rfl
    · rw [hName]
      rfl
  have hNoProvedIndex : Spec.provedIndex q.name = false := by
    rcases hOwn with hName | hName <;> rw [hName] <;> simp [Spec.provedIndex]
  have hNotDecode : q.name ≠ ``String.decodeChar := by
    rcases hOwn with hName | hName <;> rw [hName] <;> simp [Spec.provedIndex]
  have hCapacity : Spec.ArgType.nat.admits h v1 = true := by
    have hTyped' := hTyped
    simp [Spec.Request.typed, hPrivate, hArgTypes, hNoProvedIndex, hNotDecode, hArgs] at hTyped'
    exact hTyped'.2
  simp only [Bool.and_eq_true] at hEraseGuard
  have hGuardParts := hEraseGuard
  exact ⟨hGuardParts.1, hCapacity⟩

end FirTalos.Linking.Joint.ArrayAlloc
