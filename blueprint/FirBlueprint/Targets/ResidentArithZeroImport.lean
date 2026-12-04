import FirBlueprint.Targets.ResidentArithZeroImportBinary
import FirBlueprint.Targets.ResidentArithZeroImportChecks
import FirBlueprint.Targets.ResidentArithZeroImportExamples
import FirBlueprint.Targets.ResidentArithZeroImportRoundTrip

/-! Recursive arithmetic from the production LCNF compiler to closed Wasm binaries. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirBlueprint.Contracts.ArithFragment FirBlueprint.Targets.ArithFragment.Examples
open FirBlueprint.Targets.WasmBinaryDecoder
open private toString_eval from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

namespace FirBlueprint.Targets.ResidentArithZeroImport

/-- The selected bytes and module are computed once from the source program.
The preservation theorems below establish success of each operation. -/
def compiledBytes (program : Fir.LeanIR.ImpureProgram) : ByteArray :=
  let result : Except String ByteArray := do
    let symbolic ← (lowerSupported program).mapError fun _ => "lower"
    let linked ← linkImmediate symbolic
    (encodeValidated linked).mapError fun _ => "encode"
  result.toOption.getD ByteArray.empty

def compiledModule (bytes : ByteArray) : Wasm.Module :=
  (decodeWasmModule bytes).toOption.getD { funcs := [] }

abbrev factorialBytes := compiledBytes factorialProgram
abbrev factorialDecoded := compiledModule factorialBytes
abbrev triangularBytes := compiledBytes triangularSumProgram
abbrev triangularDecoded := compiledModule triangularBytes

/-- Production and execution certificate for an exported unary function.
Both the input and result are physical i32 words. -/
def RunsBytes (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (bytes : ByteArray) (decoded : Wasm.Module) (input output : UInt32) : Prop :=
  ∃ symbolic linked target, lowerSupported program = .ok symbolic ∧
    linkImmediate symbolic = .ok linked ∧ linked.imports = #[] ∧ validateModule linked = .ok () ∧
    FirTalos.adapt linked = .ok target ∧ encodeValidated linked = .ok bytes ∧
    bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
    decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
    decoded.findExport entry.toString = some 0 ∧
    ∀ {α : Type} (s : Wasm.Store α), Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 s
      [.i32 input] (fun final vs => final = s ∧ vs = [.i32 output])

attribute [local cbv_eval] toString_eval
set_option maxRecDepth 8192

private theorem compiledBytes_eq {program symbolic linked bytes}
    (lowered : lowerSupported program = .ok symbolic) (link : linkImmediate symbolic = .ok linked)
    (enc : encodeValidated linked = .ok bytes) : compiledBytes program = bytes := by
  simp [compiledBytes, lowered, link, enc, Except.mapError, Bind.bind, Except.bind, Except.toOption]

theorem factorialWasmBytesZeroImport (n : Nat) (fits : n.factorial ≤ 2147483647) :
    RunsBytes factorialProgram factorialEntry factorialBytes factorialDecoded
      (word n) (word (n.factorial)) := by
  obtain ⟨k, obj, lowered⟩ := factorialLowered
  obtain ⟨target, adapted⟩ := factorial_adapted k obj
  have link := factorial_linked k obj
  obtain ⟨validIndices, instructionsFit⟩ := factorialStatic k
  obtain ⟨bytes, decoded, encoded, header, dec, closed, exports, installed⟩ :=
    residentLinkedImage link adapted validIndices instructionsFit (factorialBounds k) (.inl rfl)
      (factorialRows k obj adapted)
  have byteEq := compiledBytes_eq lowered link encoded
  have moduleEq : compiledModule bytes = decoded := by simp [compiledModule, dec, Except.toOption]
  unfold factorialDecoded factorialBytes
  rw [byteEq, moduleEq]
  obtain ⟨_, _, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  refine ⟨_, _, target, lowered, link, rfl, factorial_validated k obj, adapted, encoded, header,
    dec, closed, ?_, ?_⟩
  · unfold Wasm.Module.findExport
    rw [exports, layout]
    cbv
  · intro host s
    exact terminatesWith_replaceHostImportsWithDefined installed (i := 5) (fn := recursiveEntry 1) rfl s
      [.i32 (word n)] [.i32 (word (n.factorial))] (factorialExecution n fits)

theorem triangularSumWasmBytesZeroImport (n : Nat) (fits : n * (n + 1) / 2 ≤ 2147483647) :
    RunsBytes triangularSumProgram triangularSumEntry triangularBytes triangularDecoded
      (word n) (word (n * (n + 1) / 2)) := by
  obtain ⟨k, obj, lowered⟩ := triangularLowered
  obtain ⟨target, adapted⟩ := triangular_adapted k obj
  have link := triangular_linked k obj
  obtain ⟨validIndices, instructionsFit⟩ := triangularStatic k
  obtain ⟨bytes, decoded, encoded, header, dec, closed, exports, installed⟩ :=
    residentLinkedImage link adapted validIndices instructionsFit (triangularBounds k) (.inl rfl)
      (triangularRows k obj adapted)
  have byteEq := compiledBytes_eq lowered link encoded
  have moduleEq : compiledModule bytes = decoded := by simp [compiledModule, dec, Except.toOption]
  unfold triangularDecoded triangularBytes
  rw [byteEq, moduleEq]
  obtain ⟨_, _, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  refine ⟨_, _, target, lowered, link, rfl, triangular_validated k obj, adapted, encoded, header,
    dec, closed, ?_, ?_⟩
  · unfold Wasm.Module.findExport
    rw [exports, layout]
    cbv
  · intro host s
    exact terminatesWith_replaceHostImportsWithDefined installed (i := 5) (fn := recursiveEntry 0) rfl s
      [.i32 (word n)] [.i32 (word (triangular n))] (triangularExecution n fits)

theorem factorialWasmBytes_5 :
    RunsBytes factorialProgram factorialEntry factorialBytes factorialDecoded 11 241 :=
  factorialWasmBytesZeroImport 5 (by decide)

theorem factorialWasmBytes_10 :
    RunsBytes factorialProgram factorialEntry factorialBytes factorialDecoded 21 7257601 :=
  factorialWasmBytesZeroImport 10 (by decide)

theorem triangularSumWasmBytes_10 :
    RunsBytes triangularSumProgram triangularSumEntry triangularBytes triangularDecoded 21 111 :=
  triangularSumWasmBytesZeroImport 10 (by decide)

end FirBlueprint.Targets.ResidentArithZeroImport
