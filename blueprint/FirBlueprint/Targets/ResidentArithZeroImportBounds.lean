import FirBlueprint.Targets.ResidentArithZeroImportPrograms
import FirBlueprint.Targets.BinaryRoundTripUnconditional
open Lean Fir.Wasm Fir.Wasm.Emit
open FirBlueprint.Targets.BinaryRoundTrip
open private IndexAgreement IndexAgreement.mk from FirBlueprint.Targets.BinaryRoundTrip
open private localLookup closedLookups closedFit controlFits controlsFit from FirBlueprint.Targets.BinaryRoundTripUnconditional
open private toString_eval from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
attribute [local cbv_eval] toString_eval instructionByteBound.eq_def instructionsByteBound.eq_def controlFits.eq_def controlsFit.eq_def
namespace FirBlueprint.Targets.ResidentArithZeroImport
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
private theorem closedStatic (m : Fir.Wasm.Module) (closed : m.imports = #[])
    (distinct : (m.functions.toList.map Function.name).Nodup)
    (exports : m.exports.toList.all fun n => (m.functions.findIdx? (·.name == n)).isSome)
    (count : m.functions.size < 2 ^ 32)
    (small : m.functions.toList.all fun f => decide (f.params.size + f.locals.size < 2 ^ 32) && controlsFit 0 f.body) :
    ModuleIndexAgreement m ∧ ModuleInstructionsFit m := by
  obtain ⟨calls, names⟩ := closedLookups m closed distinct
  constructor
  · constructor
    · exact fun f _ => IndexAgreement.mk (localLookup f) calls
    · intro n hn
      obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp exports n hn)
      exact ⟨i, found, (names n).trans (by simpa only [closed, Array.size_empty, Nat.zero_add] using found)⟩
  · intro f h
    obtain ⟨loc, safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp small f h)
    exact closedFit m f closed (of_decide_eq_true loc) count calls safe

theorem factorialStatic (k : AbiKind) :
    ModuleIndexAgreement (factorialLinked k) ∧ ModuleInstructionsFit (factorialLinked k) := by
  apply closedStatic _ rfl
  · apply of_decide_eq_true
    cbv
  · cbv
  · change 4 < 2 ^ 32
    decide
  · cbv

theorem factorialBounds (k : AbiKind) : ModuleByteBounds (factorialLinked k) := by
  constructor <;> as_aux_lemma => cbv

theorem triangularStatic (k : AbiKind) :
    ModuleIndexAgreement (triangularLinked k) ∧ ModuleInstructionsFit (triangularLinked k) := by
  apply closedStatic _ rfl
  · apply of_decide_eq_true
    cbv
  · cbv
  · change 4 < 2 ^ 32
    decide
  · cbv

theorem triangularBounds (k : AbiKind) : ModuleByteBounds (triangularLinked k) := by
  constructor <;> as_aux_lemma => cbv

end FirBlueprint.Targets.ResidentArithZeroImport
