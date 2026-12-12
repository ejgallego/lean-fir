import FirBlueprint.Targets.NatFragmentLocal

/-! Any actual generated frame with two operands whose sum requires
allocation excludes uniform address safety. No body evaluation is needed. -/

open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Provider

variable {reserve a b : Nat} {u v : Value} {l r : Word32} {hosts : ResolvedHosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {parameters : List Wasm.Value}


theorem excludes {impl : ExternalImpl} (provider : Source.ProvidesAdd impl)
    (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts entryName.toString)
    (entry : LCNFEntryCondition spec impl [] reserve rt (inputs p u v) st w parameters)
    (left : NatArgument rt u a) (right : NatArgument rt v b)
    (positive : 0 < naturalAllocationBytes (a + b)) :
    ¬ ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl := by
  intro law
  obtain ⟨id, tape, adapted, x, y, dst, _⟩ := adaptedProbe p spec.toConcreteSupportedFunction
  have args : evalArgs (inputs p u v) #[.fvar p.left.fvarId, .fvar p.right.fvarId] = .ok #[u, v] :=
    Source.operands (by simp [inputs, Fir.LeanIR.Impure.bind, lookup, p.different])
      (by simp [inputs, Fir.LeanIR.Impure.bind, lookup])
  have op : (probe p id).value = .fap ``Nat.add #[.fvar p.left.fvarId, .fvar p.right.fvarId] := rfl
  have site := Source.implementationSite p provider spec.contextProgram op rfl x y dst
    args left right (.return id)
  have step := ((Source.ofProfile p).prepare (impl := impl) (code := .return id)
    op args left right).1
  have eq : sourceCodeState ctx rt (inputs p u v) (.let (probe p id) (.return id)) =
      bodyState program rt (inputs p u v) (.let (probe p id) (.return id)) := by
    simp [sourceCodeState, bodyState, spec.contextProgram]
  rw [← eq] at step
  exact (Nat.ne_of_gt positive) (AddressSpace.localCost (result := .tobject) law
    entry.2 adapted step (.pureExternal (.inr (.inl site))))

end Provider

end FirBlueprint.Targets.NatFragment
