import FirBlueprint.Targets.NatFragmentRow
import FirBlueprint.Targets.NatAddAdmission

/-! At any canonical Nat fragment addition the generated context, syntax
and evaluated operands determine the complete production call site. -/

open private EntryProfile.externalRetained addKind from FirBlueprint.Targets.NatFragmentLowering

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

variable {decl : LCNF.LetDecl .impure} {x y : FVarId} {u v : Value} {a b : Nat}

theorem EntryProfile.callShape (p : EntryProfile program entryName)
    (thisProgram : ctx.program = program)
    (op : decl.value = .fap ``Nat.add #[.fvar x, .fvar y])
    (ty : decl.type = LCNF.ImpureType.tobject)
    (first : findLocalKind? ctx.localKinds x = some .tobject)
    (second : findLocalKind? ctx.localKinds y = some .tobject)
    (dst : findLocalKind? ctx.localKinds decl.fvarId = some .tobject)
    (args : evalArgs env #[.fvar x, .fvar y] = .ok #[u, v])
    (left : NatArgument rt u a) (right : NatArgument rt v b) :
    ∃ call : ExternalCallShape ctx validationExternals rt env decl
        (additionRuntime rt u v (a + b)) (literal rt (.nat (a + b))).2,
      call.name = ``Nat.add ∧ call.resultKind = .tobject ∧
      call.parameterKinds = #[.tobject, .tobject] ∧ call.argumentKinds = call.parameterKinds ∧
      call.declaration = p.external ∧ call.semanticArgs = #[u, v] := by
  let code : List Instruction := [.localGet x, .localGet y]
  have inputs : NatAddInputs (declarationExternalRequest p.external #[u, v]) rt a b :=
    ⟨p.externalNamed, u, v, rfl, left, right⟩
  refine ⟨{
    name := ``Nat.add
    args := #[.fvar x, .fvar y]
    rawArgumentCode := code
    argumentCode := code
    argumentKinds := #[.tobject, .tobject]
    parameterKinds := #[.tobject, .tobject]
    argumentsRefine := by simp [kindsRefine, AbiKind.refines]
    semanticArgs := #[u, v]
    declaration := p.external
    resultKind := .tobject
    response := semanticNaturalExternalResponse rt (a + b)
    valueEq := op
    nonempty := rfl
    declarationFound := thisProgram.symm ▸ p.findExternal
    declarationExternal := ⟨_, p.externalValue⟩
    valueKind := addKind op ty
    argumentsCompiled := ?_
    declarationArgumentsCompiled := ?_
    argumentsEvaluated := args
    parameterSignature := ?_
    resultCompiled := by rw [getLocal, dst]
    semanticCalled := (validation_natAdd inputs).1
    nextRuntimeEq := ?_
    sourceValueEq := rfl }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [compileArgs, compileArg, first, second, code, Bind.bind, Except.bind, pure, Except.pure]
  · simp [compileDeclarationArguments, p.externalParams, checkedDeclarationParamKind,
      checkedAbiKind?, thisProgram, p.externalLeftType, p.externalRightType, abiKind?_tobject,
      EntryProfile.externalRetained p, compileDeclarationArgument, compileArg, first, second, code,
      AbiKind.leanCompatible, AbiKind.refines, Bind.bind, Except.bind, pure, Except.pure]
  · simp [ExternalTypes.signature, p.externalParams, p.externalLeftType,
      p.externalRightType, p.externalType, abiKind?_tobject, resultKinds,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · simp [declarationExternalRequest, p.externalNamed, p.externalParams, p.externalLeftType,
      p.externalRightType, p.externalType,
      additionRuntime, additionRequest, natAddExternalOperation, FirTalos.ExternalOperation.request]

theorem EntryProfile.addSupported {impl : ExternalImpl} (p : EntryProfile program entryName)
    (provider : Source.ProvidesAdd impl)
    (thisProgram : ctx.program = program)
    (op : decl.value = .fap ``Nat.add #[.fvar x, .fvar y])
    (ty : decl.type = LCNF.ImpureType.tobject)
    (first : findLocalKind? ctx.localKinds x = some .tobject)
    (second : findLocalKind? ctx.localKinds y = some .tobject)
    (dst : findLocalKind? ctx.localKinds decl.fvarId = some .tobject)
    (args : evalArgs env #[.fvar x, .fvar y] = .ok #[u, v])
    (left : NatArgument rt u a) (right : NatArgument rt v b) (tail : LCNF.Code .impure) :
    PureNaturalExternalSupported ctx impl rt env decl tail
      (additionRuntime rt u v (a + b)) (literal rt (.nat (a + b))).2
      (naturalAllocationBytes (a + b)) := by
  obtain ⟨call, _, kind, _, equal, external, values⟩ :=
    p.callShape thisProgram op ty first second dst args left right
  apply natAdd_admission (left := a) (right := b) provider call _ kind equal.symm
  rw [external, values]
  exact ⟨p.externalNamed, u, v, rfl, left, right⟩

end FirBlueprint.Targets.NatFragment
