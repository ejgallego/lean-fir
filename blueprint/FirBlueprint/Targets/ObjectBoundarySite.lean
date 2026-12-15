import FirBlueprint.Targets.ObjectBoundary

/-! Direct construction of `SaturatedClosureCallSite` for `ObjectBoundary.Shape.call`,
together with its `compileLetValue` equation and checked result-local lookup. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

variable (s : Shape)

private theorem checkedAbiKind_receiver (tagged : Bool) :
    checkedAbiKind (receiver tagged) = .ok (kind tagged) := by
  cases tagged <;>
    simp [receiver, kind, ty, checkedAbiKind, abiKind, abiKind?_tobject, abiKind?_tagged,
      Bind.bind, Except.bind, pure, Except.pure]

/-- Checked ABI kind of the closure-call binder `s.call`. -/
theorem checkedAbiKind_call :
    checkedAbiKind s.call.type = .ok (kind s.taggedBinder) :=
  checkedAbiKind_receiver s.taggedBinder

/-- Checked result-local lookup for `s.call` in `s.ctx`, matching the
`resultLocal` premise of `reconstruct_call` and `closure_compiled_witness`. -/
theorem resultLocal_call :
    ∀ k, checkedAbiKind s.call.type = .ok k →
      getLocal s.ctx s.call.fvarId = .ok (.localGet s.call.fvarId, k) := by
  intro k hk
  rw [s.checkedAbiKind_call] at hk
  cases Except.ok.inj hk
  rfl

/-- Exact `compileLetValue` equation for the closure application `s.call`. -/
theorem compileLetValue_call :
    compileLetValue s.ctx s.call = .ok s.callCode :=
  compileLetValue_fvar_dispatch s.ctx r c (receiver s.taggedBinder) #[.fvar p]
    (kind s.taggedBinder) .tobject [.localGet p] #[.tobject]
    s.checkedAbiKind_call rfl rfl rfl

/-- Production `SaturatedClosureCallSite` for `s.call` in `s.ctx` and
`(pair a b).callerEnv`. All data projections reduce definitionally. -/
def site (a b : UInt64) : SaturatedClosureCallSite s.ctx s.call (pair a b).callerEnv where
  closureId := c
  closureKind := .tobject
  sourceClosure := .object (.heap 0)
  args := #[.fvar p]
  argumentCode := [.localGet p]
  argumentKinds := #[.tobject]
  semanticArgs := #[(pair a b).right]
  resultKind := kind s.taggedBinder
  valueEq := rfl
  kindEq := s.checkedAbiKind_call
  closureCompiled := rfl
  argumentsCompiled := rfl
  argumentsEvaluated := by
    have hLookup : lookup (pair a b).callerEnv p = some (pair a b).right := rfl
    simp [evalArgs, evalArg, hLookup]
  nonempty := rfl
  sourceLookup := rfl
  resultCompiled := rfl
  selectedTargetsFromProgram := fun h => h

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
