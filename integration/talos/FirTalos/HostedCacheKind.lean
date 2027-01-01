module

public import FirTalos.HostedDirectCall
import all Fir.Wasm.Lower
import all Fir.Compiler.Coverage

/-! Effective declaration results and retained source values share a lane.
In particular a typed declaration cannot select a reuse token. -/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm

/-- The selector preserves the declared type's ABI result lane. -/
theorem effective_result_refines_declared
    {decl : LCNF.Decl .impure} {result : AbiKind}
    (selected : effectiveDeclarationResultKind? decl = some result) :
    ∃ declared, Fir.Wasm.directAbiKind? decl.type = some declared ∧
      result.refines declared = true := by
  unfold Fir.Wasm.effectiveDeclarationResultKind? at selected
  cases classified : Fir.Wasm.abiKind? decl.type with
  | error error => simp [classified] at selected
  | ok kind? =>
      cases kind? with
      | none => simp [classified] at selected
      | some declared =>
          refine ⟨declared, by simp [Fir.Wasm.directAbiKind?, classified], ?_⟩
          simp only [classified, Bind.bind, Option.bind_some] at selected
          split at selected
          · simp_all [AbiKind.refines]
          · cases valueEq : decl.value <;> simp_all [AbiKind.refines]
            split at selected <;> try simp_all
            split at selected <;> try simp_all
            rename_i actual actualEq
            subst declared
            change (if actual = .tobject ∨ actual = .object ∨ actual = .tagged
              then some actual else some .tobject) = some result at selected
            by_cases refined : actual = .tobject ∨ actual = .object ∨ actual = .tagged
            · have selectedEq : some actual = some result := by
                simpa [refined] using selected
              have resultEq : actual = result := Option.some.inj selectedEq
              subst result
              simp [refined]
            · have selectedEq : some .tobject = some result := by
                simpa [refined] using selected
              have resultEq : AbiKind.tobject = result := Option.some.inj selectedEq
              subst result
              simp

private theorem checkedValue_ok_matchesType
    {value : Spec.Value .bits32} {ty : ImpureType}
    (notSpecial : (ty == .erased || ty == .void) = false)
    (checked : Spec.checkedValue value ty = .ok value) :
    value.matchesType ty = true := by
  unfold Spec.checkedValue at checked
  simp only [notSpecial, Bool.false_eq_true, ↓reduceIte] at checked
  by_cases hMatches : value.matchesType ty = true
  · simp [hMatches]
  · simp [hMatches, Spec.ensure] at checked

/-- With the actual source type known, any value retained by `checkedValue`
meets the selected result kind. This includes object-family `.tobject`
narrowing, erased values, and all scalar lanes. -/
theorem checkedValue_matches_effective_kind
    {decl : LCNF.Decl .impure} {value : Spec.Value .bits32} {kind : AbiKind}
    (selected : effectiveDeclarationResultKind? decl = some kind)
    (sourceType : ImpureType)
    (typeAtDecl : ImpureType.ofExpr? decl.type = some sourceType)
    (checked : Spec.checkedValue value sourceType = .ok value) :
    ValueMatchesKind kind value := by
  obtain ⟨declared, declaredAtAbi, refines⟩ := effective_result_refines_declared selected
  have sourceAtAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr?
    decl.type sourceType typeAtDecl
  have directSource : Fir.Wasm.directAbiKind? decl.type = impureTypeToAbiKind? sourceType := by
    unfold Fir.Wasm.directAbiKind?
    rw [sourceAtAbi]
    cases impureTypeToAbiKind? sourceType <;> simp
  have sourceKind : impureTypeToAbiKind? sourceType = some declared := by
    rw [directSource] at declaredAtAbi
    exact declaredAtAbi
  have compatible : kind.leanCompatible declared = true := by
    simp [AbiKind.leanCompatible, refines]
  cases sourceType with
  | void => simp [impureTypeToAbiKind?] at sourceKind
  | erased =>
      have declaredEq : declared = .erased := by
        apply Option.some.inj
        simpa [impureTypeToAbiKind?] using sourceKind.symm
      subst declared
      unfold Spec.checkedValue at checked
      have special : (ImpureType.erased == .erased || ImpureType.erased == .void) = true := by decide
      simp only [special, ↓reduceIte] at checked
      cases safe : (value.loc?.isNone && value.matchesType .tobject) with
      | false => simp [safe, Spec.ensure] at checked
      | true =>
          simp [safe, Spec.ensure] at checked
          have valueEq : value = .erased := checked.symm
          subst value
          have declaredMatches : ValueMatchesKind .erased .erased := by
            simp [ValueMatchesKind]
          exact FirTalos.HostedSteps.valueMatchesKind_of_leanCompatible compatible declaredMatches
  | object =>
      have notSpecial : (ImpureType.object == .erased || ImpureType.object == .void) = false := by decide
      have hMatches := checkedValue_ok_matchesType notSpecial checked
      have declaredMatches := FirTalos.HostedSteps.valueMatchesKind_of_matchesType sourceKind hMatches
      exact FirTalos.HostedSteps.valueMatchesKind_of_leanCompatible compatible declaredMatches
  | tagged =>
      have notSpecial : (ImpureType.tagged == .erased || ImpureType.tagged == .void) = false := by decide
      have hMatches := checkedValue_ok_matchesType notSpecial checked
      have declaredMatches := FirTalos.HostedSteps.valueMatchesKind_of_matchesType sourceKind hMatches
      exact FirTalos.HostedSteps.valueMatchesKind_of_leanCompatible compatible declaredMatches
  | tobject =>
      have notSpecial : (ImpureType.tobject == .erased || ImpureType.tobject == .void) = false := by decide
      have hMatches := checkedValue_ok_matchesType notSpecial checked
      have declaredMatches := FirTalos.HostedSteps.valueMatchesKind_of_matchesType sourceKind hMatches
      exact FirTalos.HostedSteps.valueMatchesKind_of_leanCompatible compatible declaredMatches
  | scalar scalarType =>
      have notSpecial : (ImpureType.scalar scalarType == .erased || ImpureType.scalar scalarType == .void) = false := by
        cases scalarType <;> decide
      have hMatches := checkedValue_ok_matchesType notSpecial checked
      have declaredMatches := FirTalos.HostedSteps.valueMatchesKind_of_matchesType sourceKind hMatches
      exact FirTalos.HostedSteps.valueMatchesKind_of_leanCompatible compatible declaredMatches

/-- With the source declaration type in hand, the same selector also rules
out the internal reuse-token lane. -/
theorem effective_kind_not_reuseToken_of_type
    {decl : LCNF.Decl .impure} {kind : AbiKind}
    (selected : effectiveDeclarationResultKind? decl = some kind)
    (sourceType : ImpureType)
    (typeAtDecl : ImpureType.ofExpr? decl.type = some sourceType) :
    kind ≠ .reuseToken := by
  obtain ⟨declared, declaredAtAbi, refines⟩ := effective_result_refines_declared selected
  have sourceAtAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr?
    decl.type sourceType typeAtDecl
  have directSource : Fir.Wasm.directAbiKind? decl.type = impureTypeToAbiKind? sourceType := by
    unfold Fir.Wasm.directAbiKind?
    rw [sourceAtAbi]
    cases impureTypeToAbiKind? sourceType <;> simp
  have sourceKind : impureTypeToAbiKind? sourceType = some declared := by
    rw [directSource] at declaredAtAbi
    exact declaredAtAbi
  have declaredNotToken : declared ≠ .reuseToken := by
    intro token
    subst declared
    cases sourceType with
    | void => simp [impureTypeToAbiKind?] at sourceKind
    | object => simp [impureTypeToAbiKind?] at sourceKind
    | tagged => simp [impureTypeToAbiKind?] at sourceKind
    | tobject => simp [impureTypeToAbiKind?] at sourceKind
    | erased => simp [impureTypeToAbiKind?] at sourceKind
    | scalar scalarType => cases scalarType <;> simp [impureTypeToAbiKind?] at sourceKind
  intro token
  subst kind
  cases declared with
  | reuseToken => exact declaredNotToken rfl
  | object => simp [AbiKind.refines] at refines
  | tagged => simp [AbiKind.refines] at refines
  | tobject => simp [AbiKind.refines] at refines
  | erased => simp [AbiKind.refines] at refines
  | uint8 => simp [AbiKind.refines] at refines
  | uint16 => simp [AbiKind.refines] at refines
  | uint32 => simp [AbiKind.refines] at refines
  | uint64 => simp [AbiKind.refines] at refines
  | usize => simp [AbiKind.refines] at refines
  | float32 => simp [AbiKind.refines] at refines
  | float => simp [AbiKind.refines] at refines

end FirTalos.HostedSteps
