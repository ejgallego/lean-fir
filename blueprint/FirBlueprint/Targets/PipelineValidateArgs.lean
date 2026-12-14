import FirTalos.ConcreteStructuredValidation
import FirBlueprint.Targets.RcFlowTail

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem supportedDecl_of_findDecl?
    {program : Fir.LeanIR.ImpureProgram} {fn : Name} {decl : LCNF.Decl .impure}
    (hSup : WasmSupported program) (hFind : program.findDecl? fn = some decl) :
    supportedDecl program decl = true := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  obtain ⟨_, i, hi, hGet, _⟩ := Array.find?_eq_some_iff_getElem.mp hFind
  rw [← hGet]
  exact Array.all_eq_true.mp hSup.1.1 i hi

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

/-- Extract the declaration-parameter local row, `pap` binding kind,
`supportedPartialApply`, and `supportedClosureCall` (at the post-`pap` local row
`insertLocal locals pap.fvarId papKind`, preserved across `rcPrefix`) directly
from `WasmSupported program`. No closure matcher for `name` is assumed. -/
theorem supported_pap_rcPrefix_closureCall
    {program : Fir.LeanIR.ImpureProgram}
    {entry : LCNF.Decl .impure}
    {pap decl : LCNF.LetDecl .impure}
    {steps : List (Bool × Nat)}
    {k : LCNF.Code .impure}
    {name : Name}
    {fixed args : Array (LCNF.Arg .impure)}
    (hSup : WasmSupported program)
    (hFind : program.findDecl? entry.name = some entry)
    (hBody : entry.value = .code (.let pap (rcPrefix pap.fvarId steps (.let decl k))))
    (hPap : pap.value = .pap name fixed)
    (hCall : decl.value = .fvar pap.fvarId args) :
    ∃ locals papKind callKind,
      addSupportedDeclarationParams? program entry = some locals ∧
      supportedLetDeclKind? program locals pap = some papKind ∧
      supportedPartialApply program locals papKind name fixed = true ∧
      supportedClosureCall program (insertLocal locals pap.fvarId papKind)
        callKind pap.fvarId args = true := by
  have hDecl := supportedDecl_of_findDecl? hSup hFind
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  have hMatch := hDecl.2.2
  rw [hBody] at hMatch
  cases hParams : addSupportedDeclarationParams? program entry with
  | none => simp [hParams] at hMatch
  | some locals =>
      rw [hParams] at hMatch
      dsimp only at hMatch
      have hFocus0 :
          ConcreteStructuredValidationFocus program [] locals
            (effectiveDeclarationResultKind? entry) [] []
            (.let pap (rcPrefix pap.fvarId steps (.let decl k))) :=
        ⟨hMatch⟩
      obtain ⟨papKind, hPapKind, hFocus1⟩ := hFocus0.let_eq
      have hFocus2 := focus_of_rcPrefix hFocus1
      obtain ⟨callKind, hCallKind, _⟩ := hFocus2.let_eq
      have hPA := (supportedLetDeclKind?_pap_inv hPap hPapKind).2
      have hCC := (supportedLetDeclKind?_fvar_inv hCall hCallKind).2
      exact ⟨locals, papKind, callKind, rfl, hPapKind, hPA, hCC⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
