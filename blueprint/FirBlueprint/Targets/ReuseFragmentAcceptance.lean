import FirBlueprint.Targets.ReuseFragmentLowering
import FirTalos.ConcreteResolver

/-! Counterexamples to static acceptance of parameter-sourced reuse. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete (resolveHosts)
open FirBlueprint.Contracts.ReuseFragment

namespace FirBlueprint.Targets.ReuseFragment

namespace Examples

private abbrev obj := LCNF.ImpureType.tobject

private def parameter (name : Name) : LCNF.Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type := obj, borrow := false }

private def bindLet (name : Name) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨name⟩, binderName := name, type := obj, value } tail

private def declaration (name : Name) (params : Array (LCNF.Param .impure))
    (value : LCNF.DeclValue .impure) : LCNF.Decl .impure :=
  { name, params, type := obj, levelParams := [], value, recursive := false, inlineAttr? := none }

private def ctor (name : Name) (tag size : Nat) : LCNF.CtorInfo :=
  { name, cidx := tag, size, usize := 0, ssize := 0 }

private def someInfo := ctor ``Option.some 1 1
private def noneInfo := ctor ``Option.none 0 0
private def pairInfo := ctor ``Prod.mk 0 2

def optionInPlaceIncEntry : Name := `optionInPlaceInc

private def optionBody : LCNF.Code .impure :=
  let input : FVarId := ⟨`input⟩
  .cases ⟨``Option, obj, input, #[
    .ctorAlt someInfo (bindLet `x (.oproj 0 input) <|
      .inc ⟨`x⟩ 1 true false <|
      bindLet `slot (.reset 1 input) <|
      bindLet `one (.lit (.nat 1)) <|
      bindLet `y (.fap ``Nat.add #[.fvar ⟨`x⟩, .fvar ⟨`one⟩]) <|
      .dec ⟨`x⟩ 1 true false none <|
      bindLet `out (.reuse ⟨`slot⟩ someInfo true #[.fvar ⟨`y⟩]) <|
      .return ⟨`out⟩),
    .default (bindLet `none (.ctor noneInfo #[]) <| .return ⟨`none⟩)]⟩

private def optionDecl :=
  declaration optionInPlaceIncEntry #[parameter `input] (.code optionBody)

def optionInPlaceIncProgram : ImpureProgram :=
  ⟨#[optionDecl, declaration ``Nat.add #[parameter `left, parameter `right]
    (.extern { entries := [.standard `all "lean_nat_add"] })]⟩

def pairSwapEntry : Name := `pairSwap

private def pairBody : LCNF.Code .impure :=
  let input : FVarId := ⟨`input⟩
  bindLet `left (.oproj 0 input) <|
  bindLet `right (.oproj 1 input) <|
  .inc ⟨`left⟩ 1 true false <|
  .inc ⟨`right⟩ 1 true false <|
  bindLet `slot (.reset 2 input) <|
  bindLet `out (.reuse ⟨`slot⟩ pairInfo true #[.fvar ⟨`right⟩, .fvar ⟨`left⟩]) <|
  .return ⟨`out⟩

private def pairDecl := declaration pairSwapEntry #[parameter `input] (.code pairBody)

def pairSwapProgram : ImpureProgram := ⟨#[pairDecl]⟩

theorem optionInPlaceIncSource :
    ReuseProgram optionInPlaceIncProgram optionInPlaceIncEntry ∧
      CanonicalReuseProgram optionInPlaceIncProgram := by
  constructor <;> decide +kernel

theorem pairSwapSource :
    ReuseProgram pairSwapProgram pairSwapEntry ∧ CanonicalReuseProgram pairSwapProgram := by
  constructor <;> decide +kernel

theorem optionInPlaceIncLoweringBlocked :
    ¬ ∃ symbolic, lowerSupported optionInPlaceIncProgram = .ok symbolic :=
  noLoweringOfUnsafeReuse (decl := optionDecl) (body := optionBody)
    (by simp [optionInPlaceIncProgram]) rfl (by decide +kernel)

theorem pairSwapLoweringBlocked :
    ¬ ∃ symbolic, lowerSupported pairSwapProgram = .ok symbolic :=
  noLoweringOfUnsafeReuse (decl := pairDecl) (body := pairBody)
    (by simp [pairSwapProgram]) rfl (by decide +kernel)

/-- A constructor allocated within the declaration gives the production
capacity analysis the fact it needs to accept reset followed by reuse. -/
private def localReuseBody : LCNF.Code .impure :=
  bindLet `field (.lit (.nat 7)) <|
  bindLet `cell (.ctor someInfo #[.fvar ⟨`field⟩]) <|
  bindLet `slot (.reset 1 ⟨`cell⟩) <|
  bindLet `out (.reuse ⟨`slot⟩ someInfo true #[.fvar ⟨`field⟩]) <|
  .return ⟨`out⟩

private def localReuseDecl :=
  declaration `localReuse #[parameter `unused] (.code localReuseBody)

def localReuseProgram : ImpureProgram := ⟨#[localReuseDecl]⟩

theorem localReuseCapacitySafe :
    ReuseProgram localReuseProgram `localReuse ∧ CanonicalReuseProgram localReuseProgram ∧
      reuseCapacitySafeProgram localReuseProgram = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Examples

/-- Syntactic and annotation membership do not imply acceptance by this
production pipeline. The option program is a counterexample at lowering,
before symbolic validation, adaptation, or host resolution can run. -/
theorem reuseFragmentCompilerAcceptance_refuted :
    ¬ ∀ {program : ImpureProgram} {entryName : Name},
      ReuseProgram program entryName → CanonicalReuseProgram program →
      ∃ symbolic target hosts,
        lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
        FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  intro acceptance
  obtain ⟨symbolic, _, _, lowered, _⟩ :=
    acceptance Examples.optionInPlaceIncSource.1 Examples.optionInPlaceIncSource.2
  exact Examples.optionInPlaceIncLoweringBlocked ⟨symbolic, lowered⟩

end FirBlueprint.Targets.ReuseFragment
