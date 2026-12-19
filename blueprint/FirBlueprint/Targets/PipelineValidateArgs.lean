import FirTalos.ConcreteStructuredValidation
import FirBlueprint.Targets.RcFlowTail

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Residual validation passes unchanged through any finite `rcPrefix` of
non-persistent `inc`/`dec` steps on `x`, keeping the exact same local row. -/
theorem focus_of_rcPrefix
    {program : Fir.LeanIR.ImpureProgram}
    {joins : Fir.Wasm.JoinPoints}
    {locals : Fir.Wasm.LocalKinds}
    {expectedResult : Option AbiKind}
    {facts : Fir.Wasm.SupportedCaseFacts}
    {sharing : Fir.Wasm.SupportedSharingFacts}
    {x : FVarId} {steps : List (Bool × Nat)} {tail : LCNF.Code .impure}
    (hFocus : ConcreteStructuredValidationFocus program joins locals
      expectedResult facts sharing (rcPrefix x steps tail)) :
    ConcreteStructuredValidationFocus program joins locals
      expectedResult facts sharing tail := by
  induction steps with
  | nil => exact hFocus
  | cons step rest ih =>
      rcases step with ⟨isInc, amount⟩
      cases isInc with
      | true =>
          have hSup := hFocus.supported
          change supportedCodeWithJoins program joins locals expectedResult facts sharing
            (.inc x amount true false (rcPrefix x rest tail)) = true at hSup
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true] at hSup
          exact ih ⟨hSup.2⟩
      | false =>
          have hSup := hFocus.supported
          change supportedCodeWithJoins program joins locals expectedResult facts sharing
            (.dec x amount true false none (rcPrefix x rest tail)) = true at hSup
          simp only [supportedCodeWithJoins, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true] at hSup
          exact ih ⟨hSup.2⟩

/-- Invert `supportedLetDeclKind?` on a `.pap` let-binding to recover both its
declared value ABI kind and `supportedPartialApply`. -/
theorem supportedLetDeclKind?_pap_inv
    {program : Fir.LeanIR.ImpureProgram}
    {locals : Fir.Wasm.LocalKinds}
    {pap : LCNF.LetDecl .impure}
    {papKind : AbiKind}
    {name : Name}
    {fixed : Array (LCNF.Arg .impure)}
    (hPap : pap.value = .pap name fixed)
    (hKind : supportedLetDeclKind? program locals pap = some papKind) :
    abiValueKind? pap.type = some papKind ∧
      supportedPartialApply program locals papKind name fixed = true := by
  unfold supportedLetDeclKind? at hKind
  cases hAbi : abiValueKind? pap.type with
  | none => simp [hAbi] at hKind
  | some declared =>
      rw [hAbi, hPap] at hKind
      dsimp only [Bind.bind, Option.bind] at hKind
      split at hKind
      · rename_i hPA
        cases Option.some.inj hKind
        exact ⟨rfl, hPA⟩
      · cases hKind

/-- Invert `supportedLetDeclKind?` on a `.fvar` let-binding to recover both its
declared value ABI kind and `supportedClosureCall`. -/
theorem supportedLetDeclKind?_fvar_inv
    {program : Fir.LeanIR.ImpureProgram}
    {locals : Fir.Wasm.LocalKinds}
    {decl : LCNF.LetDecl .impure}
    {callKind : AbiKind}
    {closureId : FVarId}
    {args : Array (LCNF.Arg .impure)}
    (hCall : decl.value = .fvar closureId args)
    (hKind : supportedLetDeclKind? program locals decl = some callKind) :
    abiValueKind? decl.type = some callKind ∧
      supportedClosureCall program locals callKind closureId args = true := by
  unfold supportedLetDeclKind? at hKind
  cases hAbi : abiValueKind? decl.type with
  | none => simp [hAbi] at hKind
  | some declared =>
      rw [hAbi, hCall] at hKind
      dsimp only [Bind.bind, Option.bind] at hKind
      split at hKind
      · rename_i hCC
        cases Option.some.inj hKind
        exact ⟨rfl, hCC⟩
      · cases hKind

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
