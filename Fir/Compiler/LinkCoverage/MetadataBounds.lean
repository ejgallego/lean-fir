import Fir.Compiler.LinkCoverage.MetadataCheck
import Fir.Compiler.LinkCoverage.CoreAll

/-!
# Numerical form of the remaining link checks

These tests use the byte size of a string and the highest set bit of a natural.
They do not construct a UTF-8 byte list, a limb list, or a resident function.
The arithmetic conditions are exact, including the last aligned capture
allocation. This file proves the tests against the existing compiler pipeline.
It does not change the compiler's error handling.
-/

namespace Fir.Compiler.LinkCoverageGeneral.Metadata
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage CoreCoverage

theorem limbs (n : Nat) : (Concrete.naturalLimbs n).length = n.log2 / 64 + 1 := by
  by_cases z : n = 0
  · subst n
    rw [Concrete.naturalLimbs, dite_eq_left (by decide)]
    rfl
  obtain ⟨lo, hi⟩ := Concrete.naturalLimbs_pow_bounds n (Nat.pos_of_ne_zero z)
  rw [show UInt64.size = 2 ^ 64 from rfl, ← Nat.pow_mul] at lo hi
  have := (Nat.le_log2 z).mpr lo
  have := (Nat.log2_lt z).mpr hi
  omega

theorem naturalFits_iff (n : Nat) : NaturalFits n ↔ n.log2 < naturalBits := by
  rw [NaturalFits, limbs]
  change n ≤ 2147483647 ∨ n.log2 / 64 + 1 < 536870908 ↔ n.log2 < 34359738048
  have := Nat.log2_le_self n
  omega

theorem capturesFit_iff (n : Nat) : CapturesFit n ↔ n < captureLimit := by
  change ((32 + 8 * n + 7) / 8) * 8 < 4294967296 ↔ n < 536870908
  omega

theorem operationFits_iff (op : RuntimeOp) : operationFits op = true ↔ Fits op := by
  cases op with
  | literal value k =>
    cases value with
    | str s =>
      have len : s.toUTF8.data.toList.length = s.utf8ByteSize := rfl
      simp only [operationFits, Fits, StringFits, len, decide_eq_true_eq]
    | nat n => simp only [operationFits, Fits, naturalFits_iff, decide_eq_true_eq]
    | _ => exact iff_true_intro rfl
  | closureMatches | closureProj | partialApply =>
    simp only [operationFits, Fits, capturesFit_iff, Bool.and_eq_true, decide_eq_true_eq]
  | _ => exact iff_true_intro rfl

theorem fits_iff (m : Fir.Wasm.Module) : fits m = true ↔ Widths m := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true', operationFits_iff]
  exact ⟨fun h => ⟨h.2, h.1.1, h.1.2⟩, fun h => ⟨⟨h.dispatch, h.descriptors⟩, h.ops⟩⟩

/-- Renaming affects only the names in these checks. -/
theorem prepare (m : Fir.Wasm.Module) : fits (BinaryNames.prepare m) = fits m := by
  have inv (rename : Name → Name) (op : RuntimeOp) :
      operationFits (bnOp rename op) = operationFits op := by
    cases op with
    | literal v k => cases v <;> rfl
    | _ => rfl
  unfold BinaryNames.prepare
  dsimp only
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [fits, bnRew, Bool.and_eq_true, Array.all_eq_true']
    simp only [Array.size_map, Array.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, inv]
    rfl

variable {m : Spec.Module} {entry : Name} {entries : Array Name}
  {raw lowered : Fir.Wasm.Module}

/-- Tail-call elimination preserves all three tables inspected by the check. -/
theorem tailCalls_validated (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw)
    (tail : lowerWithTailCalls m.program = .ok lowered) : fits lowered = fits raw := by
  have valid := validateModule_ok_of_validated sup (Coverage.accepted_program_names_unique acc) low
  rw [Coverage.lowerWithTailCalls_eq_of_valid low valid] at tail
  cases tail
  rfl

theorem tailCalls (acc : Accepted m entry) (sup : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw)
    (tail : lowerWithTailCalls m.program = .ok lowered) : fits lowered = fits raw :=
  tailCalls_validated acc (validated_of_supported sup) low tail

/-- An exact criterion at the input to the resident linker. -/
theorem linker_input_validated (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw)
    (tail : lowerWithTailCalls m.program = .ok lowered) :
    fits (BinaryNames.prepare lowered) = true ↔ CoreLinkableModule raw := by
  rw [prepare, tailCalls_validated acc sup low tail, fits_iff, core_iff_widths_validated acc sup low]

theorem linker_input (acc : Accepted m entry) (sup : WasmSupported m.program)
    (low : Fir.Wasm.lower m.program = .ok raw)
    (tail : lowerWithTailCalls m.program = .ok lowered) :
    fits (BinaryNames.prepare lowered) = true ↔ CoreLinkableModule raw :=
  linker_input_validated acc (validated_of_supported sup) low tail

/-- Any unexpected failure can be diagnosed on the actual module given to
the linker, using only table sizes and metadata. -/
theorem failed_check {Export Abi : Type} {lookup : ByteArray → Name → Option (Export × Abi)}
    (acc : Accepted m entry) (sup : (binaryBackend lookup).Supported m.program entries)
    {e : String} (failure : compileBinaryArtifact m.program entries = .error e)
    (unexpected : e ≠ binaryTooLargeError) :
    ∃ src, lowerWithTailCalls m.program = .ok src ∧ fits (BinaryNames.prepare src) = false := by
  obtain ⟨r, low, bad⟩ := metadata_failure_of_compile_error acc sup failure unexpected
  obtain ⟨_, src, _, _, tail, _⟩ := lowerWithTailCalls_ok_of_accepted acc sup.1
  refine ⟨src, tail, ?_⟩
  rw [prepare, tailCalls acc sup.1.1 low tail, ← Bool.not_eq_true, fits_iff]
  exact bad

end Fir.Compiler.LinkCoverageGeneral.Metadata
