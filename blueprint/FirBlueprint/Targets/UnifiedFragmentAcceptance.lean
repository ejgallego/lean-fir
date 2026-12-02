import FirBlueprint.Targets.UnifiedFragmentLowering
import FirTalos.ConcreteResolver

/-! A checked compiler artifact uses the production lowerer, validator,
adapter, and resolver. Failure retains the stage and its original error. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirTalos (AdaptedModule AdapterError)
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

structure UnifiedCompilation where
  symbolic : Fir.Wasm.Module
  target : AdaptedModule
  hosts : ResolvedHosts

inductive UnifiedCompilationError where
  | lowering (error : SupportedLoweringError)
  | adaptation (error : AdapterError)
  | resolution (error : ResolverError)

def checkUnifiedCompilation (program : ImpureProgram) :
    Except UnifiedCompilationError UnifiedCompilation := do
  let symbolic ← (lowerSupported program).mapError .lowering
  let target ← (FirTalos.adapt symbolic).mapError .adaptation
  let hosts ← (resolveHosts symbolic).mapError .resolution
  return ⟨symbolic, target, hosts⟩

/-- Acceptance evidence from a successful checked compilation, with source
hygiene and the empty cache established by the fragment judgment. -/
theorem unifiedCompilerAcceptance {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation program = .ok compiled) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
      cachedDeclarationNames program = #[] ∧
      ∃ symbolic target hosts,
        lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
        FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  refine ⟨source.namesUnique, source.supported.impureHygienic, source.supported,
    unifiedCacheEmpty source, ?_⟩
  cases lowered : lowerSupported program with
  | error => simp [checkUnifiedCompilation, lowered, Except.mapError, Bind.bind, Except.bind] at checked
  | ok symbolic =>
    cases adapted : FirTalos.adapt symbolic with
    | error =>
      simp [checkUnifiedCompilation, lowered, adapted, Except.mapError, Bind.bind, Except.bind] at checked
    | ok target =>
      cases resolved : resolveHosts symbolic with
      | error =>
        simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError,
          Bind.bind, Except.bind] at checked
      | ok hosts =>
        refine ⟨symbolic, target, hosts, rfl, ?_, adapted, resolved⟩
        cases validated : validateModule symbolic with
        | error => simp [resolveHosts, validated, Bind.bind, Except.bind] at resolved
        | ok value => cases value; rfl

namespace Examples

open LCNF.ImpureType (tobject uint64 uint8)

private def param (name : Name) (type : Expr) : LCNF.Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type, borrow := false }

private def arg (name : Name) : LCNF.Arg .impure := .fvar ⟨name⟩

private def letBind (name : Name) (type : Expr) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨name⟩, binderName := name, type, value } tail

private def ctor (name : Name) (tag fields : Nat) : LCNF.CtorInfo :=
  { name, cidx := tag, size := fields, usize := 0, ssize := 0 }

private def natImport (name : Name) (type : Expr) : LCNF.Decl .impure :=
  { name, params := #[param `left tobject, param `right tobject], type,
    value := .extern { entries := [] }, levelParams := [], recursive := false, inlineAttr? := none }

def factorialName : Name := .num .anonymous 2

private def factorialStep : LCNF.Code .impure :=
  letBind `pred tobject (.fap ``Nat.sub #[arg `n, arg `one]) <|
  letBind `recursiveResult tobject (.fap factorialName #[arg `pred]) <|
  letBind `product tobject (.fap ``Nat.mul #[arg `n, arg `recursiveResult]) <|
  .return ⟨`product⟩

private def decideFactorial : LCNF.FunDecl .impure :=
  .mk ⟨`decideFactorial⟩ `decideFactorial #[param `isZero uint8] tobject <|
    .cases ⟨``Bool, tobject, ⟨`isZero⟩,
      #[.ctorAlt (ctor ``Bool.true 1 0) (.return ⟨`one⟩), .default factorialStep]⟩

private def factorialDecl : LCNF.Decl .impure :=
  { name := factorialName, params := #[param `n tobject], type := tobject,
    value := .code <|
      letBind `zero tobject (.lit (.nat 0)) <|
      letBind `one tobject (.lit (.nat 1)) <|
      letBind `condition uint8 (.fap ``Nat.decEq #[arg `n, arg `zero]) <|
      .jp decideFactorial (.jmp decideFactorial.fvarId #[arg `condition]),
    levelParams := [], recursive := true, inlineAttr? := none }

def showcaseName : Name := .num .anonymous 1

private def finish : LCNF.FunDecl .impure :=
  .mk ⟨`finish⟩ `finish #[param `result uint64] uint64 <|
    letBind `factorial tobject (.fap factorialName #[arg `inputNat]) <|
    .dec ⟨`factorial⟩ 1 true false none <|
    .dec ⟨`option⟩ 1 true false (some 1) <|
    .return ⟨`result⟩

private def someInfo : LCNF.CtorInfo := ctor ``Option.some 1 1

private def showcaseDecl : LCNF.Decl .impure :=
  { name := showcaseName, params := #[param `inputWord uint64, param `inputNat tobject],
    type := uint64, value := .code <|
      letBind `box tobject (.box uint64 ⟨`inputWord⟩) <|
      letBind `option tobject (.ctor someInfo #[arg `box]) <|
      .jp finish <|
      .cases ⟨``Option, uint64, ⟨`option⟩, #[.ctorAlt someInfo <|
        letBind `field tobject (.oproj 0 ⟨`option⟩) <|
        letBind `unboxed uint64 (.unbox ⟨`field⟩) <|
        .jmp finish.fvarId #[arg `unboxed]]⟩,
    levelParams := [], recursive := false, inlineAttr? := none }

/-- The entry comes before its local callee and interleaves externs with code. -/
def showcaseProgram : ImpureProgram :=
  ⟨#[showcaseDecl, natImport ``Nat.decEq uint8, factorialDecl,
    natImport ``Nat.mul tobject, natImport ``Nat.sub tobject]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem showcaseAdmitted : UnifiedProgram showcaseProgram showcaseName := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

theorem factorialAdmitted : UnifiedProgram showcaseProgram factorialName := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

#guard (checkUnifiedCompilation showcaseProgram).isOk

end Examples

end FirBlueprint.Targets.UnifiedFragment
