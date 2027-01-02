module

public import Fir.LeanIR.Hygiene
meta import Fir.LeanIR.Hygiene
import all Fir.LeanIR.Hygiene

@[expose] public section

namespace Fir.LeanIR.ImpureHygiene.Tests

open Lean Lean.Compiler

private def localId : FVarId := ⟨`localVar⟩

theorem tobjectScoped (scope : List FVarId) :
    exprScoped scope LCNF.ImpureType.tobject = true :=
  exprScoped_const scope `tobj []

theorem uint64Scoped (scope : List FVarId) :
    exprScoped scope LCNF.ImpureType.uint64 = true :=
  exprScoped_const scope ``UInt64 []

/-- The proof pattern used by the Nat-add consumer still works when
`exprScoped` is unfolded. -/
theorem scopedOfEmpty (expr : Expr) (accepted : exprScoped [] expr = true)
    (scope : List FVarId) : exprScoped scope expr = true := by
  unfold exprScoped at *
  apply Array.all_eq_true.mpr
  intro fvarId member
  have impossible := Array.all_eq_true.mp accepted fvarId member
  simp at impossible

private def previousExprScoped (scope : List FVarId) (expr : Expr) : Bool :=
  (collectFVars {} expr).fvarIds.all scope.contains

private def constExpressions : List Expr :=
  [ LCNF.ImpureType.tobject, LCNF.ImpureType.uint64
  , .const `Poly [.param `u, .succ .zero, .max (.param `v) (.mvar ⟨`w⟩)] ]

private def freeExpressions : List Expr :=
  let free := Expr.fvar localId
  let type := LCNF.ImpureType.tobject
  [ free, .app type free, .app free type, .lam `x type free .default
  , .forallE `x free type .default, .letE `x type free (.bvar 0) false
  , .proj `Pair 0 free, .mdata {} free, .mdata {} (.app type free) ]

-- Executable comparisons against the previous definition, including negative
-- checks under the empty scope. These commands introduce no proof axioms.
#guard constExpressions.all fun expr =>
  exprScoped [] expr && previousExprScoped [] expr &&
    exprScoped [localId] expr && previousExprScoped [localId] expr

#guard freeExpressions.all fun expr =>
  !(exprScoped [] expr) && !(previousExprScoped [] expr) &&
    exprScoped [localId] expr && previousExprScoped [localId] expr

end Fir.LeanIR.ImpureHygiene.Tests
