import FirBlueprint.Targets.AddressSpaceLocal
import FirBlueprint.Targets.NatFragmentProviderEntry
import FirBlueprint.Targets.AdapterReturn

/-! Any fragment row can locally adapt one addition of the two
parameters into an existing fresh local. The actual body need
not perform an addition. -/

open private EntryProfile.compiledAdd from FirBlueprint.Targets.NatFragmentLowering
open private additionCallIndex findObjectSlot from FirBlueprint.Targets.NatFragmentAcceptance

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


def probe (p : EntryProfile program entryName) (id : FVarId) : LCNF.LetDecl .impure :=
  { fvarId := id, binderName := id.name, type := LCNF.ImpureType.tobject,
    value := .fap ``Nat.add #[.fvar p.left.fvarId, .fvar p.right.fvarId] }

private theorem hasLocal (valid : SourceCode borrowed [] code) :
    ∃ id : FVarId, id.name ∈ localNames code ∧ id.name ∉ borrowed := by
  cases valid with
  | ret h => cases h
  | @literal _ decl _ _ _ fresh _ | @add _ decl _ _ _ _ _ _ fresh _ =>
    exact ⟨decl.fvarId, by simp [localNames], by simpa using fresh⟩

theorem adaptedProbe (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts) :
    ∃ id tape, CodeAdapted ctx sym fn [] (.let (probe p id) (.return id)) tape ∧
      findLocalKind? ctx.localKinds p.left.fvarId = some .tobject ∧
      findLocalKind? ctx.localKinds p.right.fvarId = some .tobject ∧
      findLocalKind? ctx.localKinds id = some .tobject ∧
      id.name ∉ [p.left.fvarId.name, p.right.fvarId.name] := by
  obtain ⟨id, member, fresh⟩ := hasLocal p.sourceCode
  have locals := (Source.uniqueRow p spec).2
  have covers := (Source.Position.covered (p := p) .start locals).2
  have left := covers p.left.fvarId (by simp [Source.ofProfile, Source.Shape.paramsScope])
  have right := covers p.right.fvarId (by simp [Source.ofProfile, Source.Shape.paramsScope])
  have dst := covers id (by simp [Source.ofProfile, member])
  have compiled := EntryProfile.compiledAdd p spec.contextProgram (decl := probe p id) rfl rfl left right
  have ret := compileCode_return (context := ctx) (fvarId := id) (value := .localGet id) (kind := .tobject)
    (by simp [getLocal, dst])
  have bindings : fn.params.toList ++ fn.locals.toList = p.bindings := by
    rw [← locals, spec.localKindsExact]
    simp [functionBindings]
  obtain ⟨slot, assigned⟩ := findObjectSlot
    ([p.left.fvarId, p.right.fvarId] ++ Fir.LeanIR.ImpureHygiene.codeBinders p.code) id
    (by simp [codeBinderNames p.sourceCode, member])
  have lhs : FirTalos.findFVar? p.bindings p.left.fvarId = some 0 := by
    simp [objectRows, FirTalos.findFVar?]
  have rhs : FirTalos.findFVar? p.bindings p.right.fvarId = some 1 := by
    simp [objectRows, FirTalos.findFVar?, Ne.symm p.different]
  obtain ⟨k, _, lowered⟩ := p.lowered
  have call := additionCallIndex p k
  rw [← show sym = p.symbolic k from Except.ok.inj (spec.lowered.symm.trans lowered)] at call
  refine ⟨id, [.localGet 0, .localGet 1, .call sym.runtimeOperations.size, .localSet slot,
      .localGet slot, .ret], ⟨_, compileCode_let compiled ret, ?_⟩, left, right, dst, fresh⟩
  exact binaryImportReturnInstructions (source := fn) (labels := []) (left := p.left.fvarId)
    (right := p.right.fvarId) (result := id) (callee := .declaration ``Nat.add)
    (by rw [bindings]; exact lhs) (by rw [bindings]; exact rhs) (by rw [bindings]; exact assigned) call

end Provider

end FirBlueprint.Targets.NatFragment
