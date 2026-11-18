import FirBlueprint.Targets.NatAddValidationLocals

/-!
# Lazy-cache initializer boundary of the actual Nat-add capture

Both callable declarations have two physical parameters. The production cache
collector is partial and opaque, so its exact output remains explicit here.
-/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets

theorem natAddCachedDeclarationNames :
    cachedDeclarationNames natAddProgram =
      collectCachedCallsCode #[] (.let natAddCall (.return natAddCall.fvarId)) := by
  simp [cachedDeclarationNames, natAddCaptureSignatures.1,
    natAddCaptureBody.1, natAddCaptureBody.2.2.2]

/-- Two production collector equations suffice to determine this capture's
cache-name table, independently of successful lowering. -/
theorem natAddCachedDeclarationNamesEmptyOfCollectorEquations
    (nonemptyNamedLet : ∀ (names : Array Name) (decl : LCNF.LetDecl .impure)
      (continuation : LCNF.Code .impure) (name : Name)
      (args : Array (LCNF.Arg .impure)),
      decl.value = .fap name args → args.isEmpty = false →
      collectCachedCallsCode names (.let decl continuation) =
        collectCachedCallsCode names continuation)
    (returned : ∀ (names : Array Name) (fvarId : FVarId),
      collectCachedCallsCode names (.return fvarId) = names) :
    cachedDeclarationNames natAddProgram = #[] := by
  rw [natAddCachedDeclarationNames,
    nonemptyNamedLet #[] natAddCall (.return natAddCall.fvarId) ``Nat.add
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId]
      natAddCaptureBody.2.1 (by rfl), returned]

private theorem natAddExternalParamsNonemptyOfImport {imp : Fir.Wasm.Import}
    (imported : externalImport natAddExternalDeclaration = .ok imp) :
    imp.signature.params.isEmpty = false := by
  obtain ⟨_, _, _, _, params, _, resultType, _, _, leftType, rightType⟩ :=
    natAddCaptureSignatures
  cases classified : abiKind? LCNF.ImpureType.tobject with
  | error error =>
    simp [externalImport, ExternalTypes.signature, params, leftType, rightType,
      classified, Bind.bind, Except.bind] at imported
  | ok selected =>
    cases selected <;>
      simp [externalImport, ExternalTypes.signature, params, leftType, rightType,
        resultType, resultKinds, classified, Bind.bind, Except.bind,
        pure, Except.pure] at imported <;>
      subst imp <;> rfl

theorem natAddCallSignatureNonemptyOfLowerSupported
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) (name : Name) :
    ∀ signature, source.callSignature? (.declaration name) = some signature →
      signature.params.isEmpty = false := by
  obtain ⟨function, imp, functions, _, _, imported, imports, key, _, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  obtain ⟨localFunction, _, _, _, localFunctions, params, _, _, _, _, _⟩ :=
    natAddGeneratedLocalRowsOfLowerSupported lowered
  have functionEq : function = localFunction := by
    simpa using congrArg Array.toList (functions.symm.trans localFunctions)
  subst localFunction
  have externalNonempty := natAddExternalParamsNonemptyOfImport imported
  intro signature found
  cases matching : imp.declaration? == some name <;>
    cases internal : function.name == name <;>
    simp [Module.callSignature?, imports, functions, matching, internal] at found
  all_goals subst signature
  all_goals first | exact externalNonempty | simp [Function.signature, params]

private theorem lazyCacheValidIffEmptyOfNonemptyParameters (source : Fir.Wasm.Module)
    (nonempty : ∀ name signature,
      source.callSignature? (.declaration name) = some signature →
        signature.params.isEmpty = false) :
    source.lazyCacheInitializersValid = true ↔ source.initializers = #[] := by
  constructor
  · intro valid
    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at valid
    apply Array.eq_empty_iff_forall_not_mem.mpr
    intro name member
    have accepted := Array.all_eq_true'.mp valid.2 name member
    cases found : source.callSignature? (.declaration name) with
    | none => simp [found] at accepted
    | some signature =>
      have notNullary := nonempty name signature found
      simp [found, notNullary] at accepted
  · intro empty
    simp [Module.lazyCacheInitializersValid, empty, listAllUnique]

/-- Every possible callable target in the actual output is binary. Therefore
its production initializer predicate accepts exactly the empty initializer row. -/
theorem natAddLazyCacheValidIffInitializersEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    source.lazyCacheInitializersValid = true ↔ source.initializers = #[] :=
  lazyCacheValidIffEmptyOfNonemptyParameters source
    (natAddCallSignatureNonemptyOfLowerSupported lowered)

theorem natAddLazyCacheValidIffCachedDeclarationsEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    source.lazyCacheInitializersValid = true ↔
      cachedDeclarationNames natAddProgram = #[] := by
  rw [natAddLazyCacheValidIffInitializersEmpty lowered,
    LazyCacheGeneratedEnvironment.initializers_of_lower
      (LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered)]

/-- The remaining cache gate is precisely the output of the production partial
collector on the real captured call/return body. No validator result is assumed. -/
theorem natAddLazyCacheValidIffCollectorEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    source.lazyCacheInitializersValid = true ↔
      collectCachedCallsCode #[] (.let natAddCall (.return natAddCall.fvarId)) = #[] := by
  rw [natAddLazyCacheValidIffCachedDeclarationsEmpty lowered, natAddCachedDeclarationNames]

end FirBlueprint.Targets
