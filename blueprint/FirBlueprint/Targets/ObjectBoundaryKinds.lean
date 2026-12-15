import FirBlueprint.Targets.ObjectBoundary

/-! Effective result kinds of the two projections follow the local they return.
The declared results of both functions remain general object kinds. -/
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram


theorem findDecl?_project (s : Shape) :
    s.source.findDecl? `project = some s.target := by
  rfl

theorem findDecl?_main (s : Shape) :
    s.source.findDecl? `main = some s.caller := by
  rfl

theorem target_declarationParameterKinds? (s : Shape) :
    declarationParameterKinds? s.source s.target =
      some #[.tobject, kind s.taggedParam] := by
  rcases s with ⟨tp, tb⟩
  cases tp <;> cases tb <;> cbv

theorem target_addDeclarationParams (s : Shape) :
    addDeclarationParams s.source s.target =
      .ok [(y, kind s.taggedParam), (x, .tobject)] := by
  rcases s with ⟨tp, tb⟩
  cases tp <;> cases tb <;> cbv

theorem target_effectiveDeclarationResultKind? (s : Shape) :
    effectiveDeclarationResultKind? s.target = some (kind s.taggedParam) := by
  rcases s with ⟨tp, tb⟩
  cases tp <;> cases tb <;> cbv

theorem caller_declarationParameterKinds? (s : Shape) :
    declarationParameterKinds? s.source s.caller = some #[.tobject, .tobject] := by
  rcases s with ⟨tp, tb⟩
  cases tp <;> cases tb <;> cbv

theorem caller_addDeclarationParams (s : Shape) :
    addDeclarationParams s.source s.caller = .ok [(p, .tobject), (u, .tobject)] := by
  rcases s with ⟨tp, tb⟩
  cases tp <;> cases tb <;> cbv

theorem caller_effectiveDeclarationResultKind? (s : Shape) :
    effectiveDeclarationResultKind? s.caller = some (kind s.taggedBinder) := by
  rcases s with ⟨tp, tb⟩
  cases tp <;> cases tb <;> cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
