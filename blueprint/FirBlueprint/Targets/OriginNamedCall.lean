import FirBlueprint.Targets.ClosureControlOrigin
import Fir.Wasm.WellFormed

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem supportedFap_full
    {p : ImpureProgram} {locals : Fir.Wasm.LocalKinds}
    {decl : LCNF.LetDecl .impure} {kind : Fir.Wasm.AbiKind}
    {fn : Name} {args : Array (LCNF.Arg .impure)} {target : LCNF.Decl .impure}
    (supported : Fir.Wasm.supportedLetDeclKind? p locals decl = some kind)
    (call : decl.value = .fap fn args)
    (found : p.findDecl? fn = some target) :
    args.size = target.params.size := by
  unfold Fir.Wasm.supportedLetDeclKind? at supported
  rw [call] at supported
  cases hDeclType : Fir.Wasm.abiValueKind? decl.type with
  | none =>
      simp [hDeclType, Bind.bind, Option.bind] at supported
  | some declared =>
      simp only [hDeclType, Bind.bind, Option.bind] at supported
      by_cases hNamed : Fir.Wasm.supportedNamedCall p locals declared fn args = true
      · unfold Fir.Wasm.supportedNamedCall at hNamed
        rw [found] at hNamed
        cases hArgs : Fir.Wasm.supportedDeclarationArgumentKinds? p locals target args with
        | none =>
            simp [hArgs] at hNamed
        | some argKinds =>
            unfold Fir.Wasm.supportedDeclarationArgumentKinds? at hArgs
            by_cases hSize : args.size = target.params.size
            · exact hSize
            · have hNe : (args.size != target.params.size) = true := by
                simp [hSize]
              simp [hNe] at hArgs
      · simp [hNamed] at supported

theorem supportedLet_origin
    {p : ImpureProgram} {names : Array Name} {locals : Fir.Wasm.LocalKinds}
    {decl : LCNF.LetDecl .impure} {kind : Fir.Wasm.AbiKind}
    (supported : Fir.Wasm.supportedLetDeclKind? p locals decl = some kind)
    (papCovered : ∀ fn args, decl.value = .pap fn args → names.contains fn = true) :
    LetOrigin p names decl.value := by
  cases hVal : decl.value with
  | pap fn args =>
      simpa [LetOrigin] using papCovered fn args hVal
  | fap fn args =>
      intro target found lt
      have hEq := supportedFap_full supported hVal found
      omega
  | _ =>
      trivial

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
