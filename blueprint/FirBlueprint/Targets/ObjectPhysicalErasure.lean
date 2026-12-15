import FirBlueprint.Targets.ObjectAccepted
import FirBlueprint.Targets.ObjectHostErasure
import FirBlueprint.Targets.ObjectReturnKind
import FirBlueprint.Targets.ObjectDispatchRun
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)


open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

/-- The physical Wasm module `s.physical s.symbolic` depends only on
`s.taggedBinder`, erasing the parameter-kind distinction `s.taggedParam`. -/
theorem physical_eq_of_taggedBinder_eq (s t : Shape)
    (h : s.taggedBinder = t.taggedBinder) :
    s.physical s.symbolic = t.physical t.symbolic := by
  rcases s with ⟨_, sb⟩
  rcases t with ⟨_, tb⟩
  dsimp only at h
  subst h
  rfl

/-- With the binder fixed, changing the second parameter affects neither
the actual compiled module nor the resolved hosts. A common provider also
gives the same initial store. -/
theorem compiled_erasure (t : Shape)
    (binder : s.taggedBinder = t.taggedBinder)
    {left right : UnifiedCompilation}
    (l : checkUnifiedCompilation s.source = .ok left)
    (r : checkUnifiedCompilation t.source = .ok right) :
    left.target.wasmModule = right.target.wasmModule ∧ left.hosts = right.hosts ∧
    ∀ provider, initialStore left.symbolic left.target.wasmModule provider =
      initialStore right.symbolic right.target.wasmModule provider := by
  obtain ⟨cl, hl, symL, wl, _⟩ := s.accepted
  obtain ⟨cr, hr, symR, wr, _⟩ := t.accepted
  have eql : cl = left := Except.ok.inj (hl.symm.trans l)
  have eqr : cr = right := Except.ok.inj (hr.symm.trans r)
  subst cl cr
  have phys := wl.trans ((s.physical_eq_of_taggedBinder_eq t binder).trans wr.symm)
  have resolvedL := (compilationEquations l).2.2.2
  have resolvedR := (compilationEquations r).2.2.2
  rw [symL, s.resolveHosts_eq_of_taggedBinder t s.valid t.valid binder] at resolvedL
  rw [symR] at resolvedR
  refine ⟨phys, Except.ok.inj (resolvedL.symm.trans resolvedR), ?_⟩
  intro provider
  rw [symL, symR, phys, s.initialStore_eq_shape t]

/-- With a general result binder, the call may demand a tagged parameter
even though the caller local has general kind. The earlier result transfers because the complete physical execution is unchanged. -/
theorem general_binder_return (binder : s.taggedBinder = false)
    {compiled : UnifiedCompilation} (checked : checkUnifiedCompilation s.source = .ok compiled)
    (a b : UInt64) (ha : a.toNat ≤ maxImmediatePayload) (hb : b.toNat ≤ maxImmediatePayload)
    (provider : ConcreteExternalImpl) (tail : List Wasm.Value) :
    ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
      (initialStore compiled.symbolic compiled.target.wasmModule provider) ((pair a b).inputs ++ tail)
      (RefinedReturnPost (pair a b).consumed (pair a b).answer .tobject tail) := by
  let base : Shape := ⟨false, false⟩
  obtain ⟨reference, compiledBase, symbolic, _⟩ := base.accepted
  have bound : reference.symbolic.imports.size ≤ UInt32.size := by
    rw [symbolic, base.symbolic_imports_size]
    decide
  obtain ⟨same, hosts, state⟩ := s.compiled_erasure base binder checked compiledBase
  rw [state provider, hosts, same]
  exact ((pair a b).checked_export_returns compiledBase bound ha hb).2.2 provider tail

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
