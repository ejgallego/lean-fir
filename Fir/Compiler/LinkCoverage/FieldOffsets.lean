import Fir.Compiler.LinkCoverage.Probes

/-! Field offsets that do not fit are rejected. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ## Part 1B: Fixed Regressions for Gap 2 (`projectionOffsetOverflow`) -/

/-- Regression program for Gap 2a (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`main (p : object, borrow := true) : uint32 := let v : tobject := .oproj (2^30) p; let r : uint32 := .lit (.uint32 0); return r`.
Rejected by `WasmSupported` because `headerBytes + objectSlotBytes * 2^30 = 4294967328 ≥ UInt32.size`. -/
def bigOprojCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let v : FVarId := ⟨`v⟩
  let r : FVarId := ⟨`r⟩
  let letV : LCNF.LetDecl .impure :=
    { fvarId := v, binderName := `v, type := LCNF.ImpureType.tobject, value := .oproj (2 ^ 30) p }
  let letR : LCNF.LetDecl .impure :=
    { fvarId := r, binderName := `r, type := LCNF.ImpureType.uint32, value := .lit (.uint32 0) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint32
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := true }]
    value := .code (.let letV (.let letR (.return r)))
    inlineAttr? := none }

def bigOprojCounterexampleProgram : ImpureProgram :=
  { decls := #[bigOprojCounterexampleDecl] }

def bigOprojCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigOprojCounterexampleProgram

/-- Regression program for Gap 2b (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`main (p : object, borrow := true) : uint8 := let b : uint8 := .sproj (2^30) 0 p; return b`.
Rejected by `WasmSupported` because `headerBytes + objectSlotBytes * 2^30 + 0 = 4294967328 ≥ UInt32.size`. -/
def bigSprojCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let b : FVarId := ⟨`b⟩
  let letB : LCNF.LetDecl .impure :=
    { fvarId := b, binderName := `b, type := LCNF.ImpureType.uint8, value := .sproj (2 ^ 30) 0 p }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint8
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := true }]
    value := .code (.let letB (.return b))
    inlineAttr? := none }

def bigSprojCounterexampleProgram : ImpureProgram :=
  { decls := #[bigSprojCounterexampleDecl] }

def bigSprojCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigSprojCounterexampleProgram

/-- Regression program for Gap 2c (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`.oset` with index `2^30` (`headerBytes + objectSlotBytes * 2^30 = 4294967328 ≥ UInt32.size`). -/
def bigOsetCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let r : FVarId := ⟨`r⟩
  let letR : LCNF.LetDecl .impure :=
    { fvarId := r, binderName := `r, type := LCNF.ImpureType.uint32, value := .lit (.uint32 0) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint32
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := false }]
    value := .code (.oset p (2 ^ 30) .erased (.let letR (.return r)))
    inlineAttr? := none }

def bigOsetCounterexampleProgram : ImpureProgram :=
  { decls := #[bigOsetCounterexampleDecl] }

def bigOsetCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigOsetCounterexampleProgram

/-- Regression program for Gap 2d (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`.sset` with width `2^30` and offset `0` (`headerBytes + objectSlotBytes * 2^30 + 0 = 4294967328 ≥ UInt32.size`). -/
def bigSsetCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let b : FVarId := ⟨`b⟩
  let letB : LCNF.LetDecl .impure :=
    { fvarId := b, binderName := `b, type := LCNF.ImpureType.uint8, value := .lit (.uint8 0) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint8
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := false }]
    value := .code (.let letB (.sset p (2 ^ 30) 0 b LCNF.ImpureType.uint8 (.return b)))
    inlineAttr? := none }

def bigSsetCounterexampleProgram : ImpureProgram :=
  { decls := #[bigSsetCounterexampleDecl] }

def bigSsetCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigSsetCounterexampleProgram

private theorem main_toString : (`main : Name).toString = "main" := by
  have hNoEsc : nameNeedsNoEscape "main" (by decide +kernel) = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst ("main").front &&
        (("main").toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true]
      refine ⟨by decide +kernel, ?_⟩
      simp only [Substring.Raw.all]
      have hList : (("main").toRawSubstring.drop 1).toSlice?.get!.copy.toList =
          "ain".toList := by decide +kernel
      simp [hList]; decide
    rw [h2, Bool.or_true]
  have hEscPart : Name.escapePart "main" false = some "main" := by
    unfold Name.escapePart
    rw [dite_eq_left (by decide +kernel)]
    simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]
  unfold Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hEscPart]; rfl
  · rfl

theorem main_binaryPlain : binaryPlain `main = true := by
  unfold binaryPlain ordinary
  rw [main_toString]
  have hNoDot : ∀ c ∈ ("main").toList, c ≠ '.' := by decide +kernel
  have hRead : symReadOrdinary "main" = `main := by
    unfold symReadOrdinary String.splitOn
    rw [ite_eq_right (by decide)]
    rw [splitOnAux_no_dot hNoDot 0]
    have hNat : ("main").toNat? = none := by
      simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat]
    simp [hNat]
  have h1 : "main".startsWith "#fir$" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide +kernel
  have h2 : "main".startsWith "fir_" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide +kernel
  have h3 : "main".startsWith "_fir_" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide +kernel
  simp [hRead, h1, h2, h3]

theorem simple_id_toString (s : String) (hNE : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList).all Lean.isIdRest = true) :
    (Name.mkSimple s).toString = s := by
  have hNoEsc : nameNeedsNoEscape s hNE = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst s.front && (s.toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true, hFirst, true_and]
      simp only [Substring.Raw.all]
      simpa using hRest
    rw [h2, Bool.or_true]
  have hEscPart : Name.escapePart s false = some s := by
    unfold Name.escapePart
    rw [dite_eq_left hNE]
    simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]
  unfold Name.mkSimple Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hEscPart]; rfl
  · rfl

private theorem simple_binaryLocalPlain (s : String)
    (hToStr : (Name.mkSimple s).toString = s)
    (hNoDot : ∀ c ∈ s.toList, c ≠ '.')
    (hNotNat : s.toNat? = none)
    (hNotEsc : s.startsWith "#fir$" = false)
    (hNotFir : s.startsWith "_fir_" = false)
    (hNotInl : s.startsWith "inline" = false) :
    binaryLocalPlain (Name.mkSimple s) = true := by
  unfold binaryLocalPlain ordinary
  rw [hToStr]
  have hRead : symReadOrdinary s = Name.mkSimple s := by
    unfold symReadOrdinary String.splitOn
    rw [ite_eq_right (by decide)]
    rw [splitOnAux_no_dot hNoDot 0]
    simp [hNotNat, Name.mkSimple]
  simp [hRead, hNotEsc, hNotFir, hNotInl]

private theorem p_binaryLocalPlain : binaryLocalPlain `p = true :=
  simple_binaryLocalPlain "p"
    (simple_id_toString "p" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem u_binaryLocalPlain : binaryLocalPlain `u = true :=
  simple_binaryLocalPlain "u"
    (simple_id_toString "u" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem v_binaryLocalPlain : binaryLocalPlain `v = true :=
  simple_binaryLocalPlain "v"
    (simple_id_toString "v" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem r_binaryLocalPlain : binaryLocalPlain `r = true :=
  simple_binaryLocalPlain "r"
    (simple_id_toString "r" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

theorem r0_binaryLocalPlain : binaryLocalPlain `r0 = true :=
  simple_binaryLocalPlain "r0"
    (simple_id_toString "r0" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

theorem r1_binaryLocalPlain : binaryLocalPlain `r1 = true :=
  simple_binaryLocalPlain "r1"
    (simple_id_toString "r1" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

theorem callSiteRewritesForStep_runtime_getTag (s : ResidentLinker.Step) :
    (rlCallSiteRewritesForStep s).all (fun r =>
      match r.target with | .runtime ro => ro == .getTag | .declaration _ => true) = true := by
  cases s <;> (unfold rlCallSiteRewritesForStep; decide +kernel)

/-- **Positive Regression (Gap 2a FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.oproj (2^30)` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigOprojCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigOprojCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigOprojCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigOprojCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigOprojCounterexampleProgram bigOprojCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigOprojCounterexampleDecl (by simp [bigOprojCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigOprojCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigOprojCounterexampleProgram bigOprojCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

/-- **Positive Regression (Gap 2b FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.sproj (2^30) 0` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigSprojCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigSprojCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigSprojCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigSprojCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigSprojCounterexampleProgram bigSprojCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigSprojCounterexampleDecl (by simp [bigSprojCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigSprojCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigSprojCounterexampleProgram bigSprojCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

/-- **Positive Regression (Gap 2c FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.oset _ (2^30)` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigOsetCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigOsetCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigOsetCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigOsetCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigOsetCounterexampleProgram bigOsetCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigOsetCounterexampleDecl (by simp [bigOsetCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigOsetCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigOsetCounterexampleProgram bigOsetCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

/-- **Positive Regression (Gap 2d FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.sset _ (2^30) 0` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigSsetCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigSsetCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigSsetCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigSsetCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigSsetCounterexampleProgram bigSsetCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigSsetCounterexampleDecl (by simp [bigSsetCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigSsetCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigSsetCounterexampleProgram bigSsetCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

end Fir.Compiler.LinkCoverage
