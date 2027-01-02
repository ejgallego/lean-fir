module

public import FirTalos.Binary.TailStable
import all Fir.Wasm.Emit.TailCall

@[expose] public section

set_option autoImplicit false
open Fir.Wasm.Emit
open private functionBodyFallsThrough_of_checked freshLoopLabel_not_contains insideRestart
  rewrittenCode suffixesChecked entryRestart rewriteInstructions_preserves_check closeRestart
  checkWrapper checkFinalReturn
  from Fir.Wasm.Emit.TailCall
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  functionBodyFallsThrough rewriteInstructions rewriteInstruction freshLoopLabel)
open Fir.Wasm.Emit.TailCall (restartInstructions)

namespace FirTalos.Binary.RuntimeDecrementAdapt

theorem noFall_rewrite {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (member : f ∈ m.functions.toList)
    (h : functionBodyFallsThrough f = false) :
    functionBodyFallsThrough (TailCall.rewriteFunction f).1 = false := by
  unfold TailCall.rewriteFunction
  split
  · exact h
  · rename_i hasSelfTail
    obtain ⟨_, _, before, original, closed, result⟩ :=
      Fir.Wasm.validateFunction_facts
        (Fir.Wasm.validateFunction_ok_of_validateModule m f valid member)
    have beforeNoFall : before.fallthrough = none := by
      have agrees := functionBodyFallsThrough_of_checked original
      rw [h] at agrees
      cases fall : before.fallthrough with
      | none => rfl
      | some stack => simp [fall] at agrees
    have originalRestart :=
      Fir.Wasm.checkInstructions_append_labels original [⟨freshLoopLabel f, some []⟩]
    obtain ⟨after, checked, falls, agrees⟩ :=
      rewriteInstructions_preserves_check (suffixesChecked f (freshLoopLabel f))
        (entryRestart m f member valid) (freshLoopLabel_not_contains f) originalRestart
    have afterNoFall : after.fallthrough = none := falls.symm.trans beforeNoFall
    have only := closeRestart closed ⟨falls, agrees⟩
    let code := if functionBodyFallsThrough f then rewrittenCode f ++ [.ret] else rewrittenCode f
    let loop := [Fir.Wasm.Instruction.loop (freshLoopLabel f) code]
    have wraps :
        Fir.Wasm.checkInstructions (Fir.Wasm.validationContext m.checkIndex m f) (some []) loop =
          .ok { fallthrough := none } := by
      unfold loop code
      rw [h]
      exact checkWrapper checked afterNoFall only
    have wraps' :
        Fir.Wasm.checkInstructions
          (Fir.Wasm.validationContext m.checkIndex m {f with body := loop})
          (some []) loop = .ok { fallthrough := none } := by
      rw [← Fir.Wasm.checkInstructions_change_body m.checkIndex m f loop loop (some [])]
      exact wraps
    change functionBodyFallsThrough {f with body := loop} = false
    rw [functionBodyFallsThrough_of_checked wraps']
    rfl

end FirTalos.Binary.RuntimeDecrementAdapt
