module

public import Fir.Compiler.Contract

/-!
# The domain checked by the executable Wasm validator

The local closure-flow diagnostic is stronger than validation. These predicates
let the coverage proofs use exactly the checks the validator performs, while the
hosted backend keeps the closure-flow diagnostic.
-/

@[expose] public section

namespace Fir.Compiler
open Lean Fir.LeanIR Fir.Wasm Fir.Compiler.Contract

theorem validated_of_supported {p : ImpureProgram} (h : WasmSupported p) :
    ValidatedProgram p := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2⟩

private theorem forM_ok {α ε : Type} (xs : Array α) (f : α → Except ε Unit) :
    xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  unfold Array.forM
  rw [← Array.foldlM_toList]
  simp only [← Array.mem_toList_iff]
  generalize xs.toList = l
  induction l with
  | nil => simp [pure, Except.pure]
  | cons a l ih =>
    cases h : f a with
    | error e => simp [List.foldlM_cons, h, Bind.bind, Except.bind]
    | ok u => cases u; simp [List.foldlM_cons, h, Bind.bind, Except.bind, ih]

theorem validated_iff (p : ImpureProgram) :
    ValidatedProgram p ↔ validateSupported p = .ok () := by
  rw [validateSupported, forM_ok]
  simp only [ValidatedProgram, reuseCapacitySafeProgram, Array.all_eq_true']
  rw [← forall_and]
  apply forall_congr'
  intro d
  rw [← forall_and]
  apply forall_congr'
  intro _
  cases h : d.value with
  | extern | code => simp [validateSupportedDecl, h, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

theorem validatedEntries_of_supported {p : ImpureProgram} {es : Array Name}
    (h : SupportedEntries p es) : ValidatedEntries p es :=
  ⟨validated_of_supported h.1, h.2⟩

theorem validatedBinary_of_supported {Export Abi : Type}
    {lookup : ByteArray → Name → Option (Export × Abi)} {p : ImpureProgram} {es : Array Name}
    (h : (binaryBackend lookup).Supported p es) : ValidatedBinary p es :=
  h

end Fir.Compiler
