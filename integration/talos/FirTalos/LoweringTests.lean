import Fir.Wasm.WellFormed
import FirTalos.Adapter

/-!
# Lowering regressions

These programs once lowered to the wrong Wasm types. The first calls a cached
constant whose result is more precise than its call site. The second passes
an erased type parameter through generated wrappers. Each `#guard` runs the
real lowering.
-/

namespace FirTalos.Concrete.LoweringTests

open Lean
open Lean.Compiler
open Fir.Wasm

/-- Regression for the exact effective-result cache lane. A source `.tobject`
annotation may call a declaration whose body proves an `.object` result; the
generated cache value lane and publication operation must both use `.object`,
and the resulting module must adapt successfully. -/
private def lazyCacheRefinementResult : FVarId :=
  FVarId.mk `FirTalos.Concrete.LoweringTests.lazyCacheResult

private def lazyCacheRefinementTarget : LCNF.Decl .impure :=
  { name := `FirTalos.Concrete.LoweringTests.lazyCacheTarget
    levelParams := []
    type := LCNF.ImpureType.object
    params := #[]
    value := .code (.unreach LCNF.ImpureType.object)
    safe := true
    recursive := false
    inlineAttr? := none }

private def lazyCacheRefinementCaller : LCNF.Decl .impure :=
  { name := `FirTalos.Concrete.LoweringTests.lazyCacheCaller
    levelParams := []
    type := LCNF.ImpureType.tobject
    params := #[]
    value := .code <|
      .let
        { fvarId := lazyCacheRefinementResult
          binderName := lazyCacheRefinementResult.name
          type := LCNF.ImpureType.tobject
          value :=
            .fap
              `FirTalos.Concrete.LoweringTests.lazyCacheTarget #[] }
        (.return lazyCacheRefinementResult)
    safe := true
    recursive := false
    inlineAttr? := none }

private def lazyCacheRefinementProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[lazyCacheRefinementTarget, lazyCacheRefinementCaller] }

#guard Fir.Wasm.supportedProgram lazyCacheRefinementProgram

#guard
  match Fir.Wasm.lowerSupported lazyCacheRefinementProgram with
  | .error _ => false
  | .ok source =>
      source.initializers ==
          #[`FirTalos.Concrete.LoweringTests.lazyCacheTarget,
            `FirTalos.Concrete.LoweringTests.lazyCacheCaller] &&
        source.cacheGlobalKinds == #[.uint32, .object, .uint32, .tobject] &&
        match adapt source with
        | .ok _ => true
        | _ => false

/-!
The erased generic-parameter admission used by compiler-generated `_boxed`
facades is deliberately structural. This executable proof fixture mirrors the
relevant final-LCNF shape without relying on a declaration suffix: a raw
`tobject` parameter is accepted as `.erased` only because its sole use follows
an exact `tobject → tagged → void` named-forwarding path. The middle edge is
Lean's `ExplicitBoxing` shape; no ordinary tagged value is admitted.
-/

private def erasedFacadeAlpha : FVarId :=
  ⟨`FirTalos.Concrete.LoweringTests.erasedFacadeAlpha⟩

private def erasedFacadeCaptured : FVarId :=
  ⟨`FirTalos.Concrete.LoweringTests.erasedFacadeCaptured⟩

private def erasedFacadeValue : FVarId :=
  ⟨`FirTalos.Concrete.LoweringTests.erasedFacadeValue⟩

private def erasedFacadeResult : FVarId :=
  ⟨`FirTalos.Concrete.LoweringTests.erasedFacadeResult⟩

private def erasedFacadeClosure : FVarId :=
  ⟨`FirTalos.Concrete.LoweringTests.erasedFacadeClosure⟩

private def erasedFacadeParam (id : FVarId) (type : Expr) :
    LCNF.Param .impure :=
  { fvarId := id, binderName := id.name, type, borrow := false }

private def erasedFacadeTarget : LCNF.Decl .impure :=
  { name := `FirTalos.Concrete.LoweringTests.erasedFacadeTarget
    levelParams := []
    type := LCNF.ImpureType.tobject
    params := #[
      erasedFacadeParam erasedFacadeAlpha LCNF.ImpureType.void,
      erasedFacadeParam erasedFacadeCaptured LCNF.ImpureType.tobject,
      erasedFacadeParam erasedFacadeValue LCNF.ImpureType.tobject]
    value := .code (.return erasedFacadeCaptured)
    safe := true
    recursive := false
    inlineAttr? := none }

private def erasedFacadeBridge : LCNF.Decl .impure :=
  { name := `FirTalos.Concrete.LoweringTests.erasedFacadeBridge
    levelParams := []
    type := LCNF.ImpureType.tobject
    params := #[
      erasedFacadeParam erasedFacadeAlpha LCNF.ImpureType.tagged,
      erasedFacadeParam erasedFacadeCaptured LCNF.ImpureType.tobject,
      erasedFacadeParam erasedFacadeValue LCNF.ImpureType.tobject]
    value := .code <| .let
      { fvarId := erasedFacadeResult
        binderName := erasedFacadeResult.name
        type := LCNF.ImpureType.tobject
        value := .fap erasedFacadeTarget.name #[
          .fvar erasedFacadeAlpha,
          .fvar erasedFacadeCaptured,
          .fvar erasedFacadeValue] }
      (.return erasedFacadeResult)
    safe := true
    recursive := false
    inlineAttr? := none }

private def erasedFacade : LCNF.Decl .impure :=
  { name := `FirTalos.Concrete.LoweringTests.erasedFacade
    levelParams := []
    type := LCNF.ImpureType.tobject
    params := #[
      erasedFacadeParam erasedFacadeAlpha LCNF.ImpureType.tobject,
      erasedFacadeParam erasedFacadeCaptured LCNF.ImpureType.tobject,
      erasedFacadeParam erasedFacadeValue LCNF.ImpureType.tobject]
    value := .code <| .let
      { fvarId := erasedFacadeResult
        binderName := erasedFacadeResult.name
        type := LCNF.ImpureType.tobject
        value := .fap erasedFacadeBridge.name #[
          .fvar erasedFacadeAlpha,
          .fvar erasedFacadeCaptured,
          .fvar erasedFacadeValue] }
      (.return erasedFacadeResult)
    safe := true
    recursive := false
    inlineAttr? := none }

private def erasedFacadeCaller : LCNF.Decl .impure :=
  { name := `FirTalos.Concrete.LoweringTests.erasedFacadeCaller
    levelParams := []
    type := LCNF.ImpureType.tobject
    params := #[]
    value := .code <| .let
      { fvarId := erasedFacadeClosure
        binderName := erasedFacadeClosure.name
        type := LCNF.ImpureType.tobject
        value := .pap erasedFacade.name #[.erased] }
      (.return erasedFacadeClosure)
    safe := true
    recursive := false
    inlineAttr? := none }

private def erasedFacadeProgram : Fir.LeanIR.ImpureProgram :=
  { decls := #[erasedFacadeTarget, erasedFacadeBridge, erasedFacade,
      erasedFacadeCaller] }

#guard Fir.Wasm.erasedOnlyParameter erasedFacadeProgram erasedFacadeBridge
  erasedFacadeBridge.params[0]!

#guard Fir.Wasm.declarationParameterKinds? erasedFacadeProgram erasedFacadeBridge ==
  some #[.erased, .tobject, .tobject]

#guard Fir.Wasm.erasedOnlyParameter erasedFacadeProgram erasedFacade
  erasedFacade.params[0]!

#guard Fir.Wasm.declarationParameterKinds? erasedFacadeProgram erasedFacade ==
  some #[.erased, .tobject, .tobject]

#guard
  match Fir.Wasm.lowerSupported erasedFacadeProgram with
  | .error _ => false
  | .ok module =>
      module.runtimeOperations.contains <|
        .partialApply erasedFacade.name 3 1 #[.erased] .tobject

end FirTalos.Concrete.LoweringTests
