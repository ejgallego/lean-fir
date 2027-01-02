import FirTalos.Binary.NatDivEstimate

/-! # Exact decoding of the short-quotient arm -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivShort

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivHalf (part addr write)
open FirTalos.Binary.NatDivPrefix
open Fir.Wasm.Concrete.NatQuotientDigits
open FirTalos.Binary.NatDivTransfer (worker)


open FirTalos.ResidentArrayReads (instructions_append)
open private divShortQuotient normalizedTop limbAddress DigitPass divDigitPass divLocal
  returnNatural64 allocateNaturalLimbs asNaturalObject
  leftParam rightParam leftCountLocal rightCountLocal indexLocal countLocal partCountLocal
  wordLocal divOutLocal divB64Local divRem64Local divCur64Local divTmp64Local divAux64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private DigitPass.compare DigitPass.measure DigitPass.write from Fir.Wasm.Emit.ResidentNatArithmetic

def endCode (div : Bool) (make big : Nat) :=
  if div then return64 16 make else remainderCode make big

def shortCode (div : Bool) (make big : Nat) :=
  normalize 0 17 18 ++ normalize 1 19 16 ++ (divide ++ [.loop 0 0 (retry div)]) ++
    endCode div make big

set_option maxRecDepth 8192 in
set_option maxHeartbeats 950000 in
theorem short_adapted {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (H : Makers sm n g) (div : Bool) (labels : LabelContext) :
    instructions sm (worker div) labels (divShortQuotient div) =
      .ok (shortCode div H.make H.big) := by
  let loc := (worker div).params.toList ++ (worker div).locals.toList
  have h0 : findFVar? loc leftParam = some 0 := by unfold loc; cases div <;> decide
  have h1 : findFVar? loc rightParam = some 1 := by unfold loc; cases div <;> decide
  have h2 : findFVar? loc leftCountLocal = some 2 := by unfold loc; cases div <;> decide
  have h3 : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases div <;> decide
  have h4 : findFVar? loc indexLocal = some 4 := by unfold loc; cases div <;> decide
  have h9 : findFVar? loc countLocal = some 9 := by unfold loc; cases div <;> decide
  have h10 : findFVar? loc partCountLocal = some 10 := by unfold loc; cases div <;> decide
  have h11 : findFVar? loc wordLocal = some 11 := by unfold loc; cases div <;> decide
  have h13 : findFVar? loc divOutLocal = some 13 := by unfold loc; cases div <;> decide
  have h16 : findFVar? loc divB64Local = some 16 := by unfold loc; cases div <;> decide
  have h17 : findFVar? loc divRem64Local = some 17 := by unfold loc; cases div <;> decide
  have h18 : findFVar? loc divCur64Local = some 18 := by unfold loc; cases div <;> decide
  have h19 : findFVar? loc divTmp64Local = some 19 := by unfold loc; cases div <;> decide
  have h20 : findFVar? loc divAux64Local = some 20 := by unfold loc; cases div <;> decide
  unfold loc at h0 h1 h2 h3 h4 h9 h10 h11 h13 h16 h17 h18 h19 h20
  have loop := instructions_append (adapted sm div (some (divLocal "correctEstimate") :: labels)
    (check div)) (ys := [
      .localGet divCur64Local,.localGet divRem64Local,.i64GtU,
      .ifElse [.localGet divB64Local,.i64Const .uint64 1,.i64Sub,.localSet divB64Local,
        .br (divLocal "correctEstimate")] []]) (b := compare) (by
        simp only [instructions,instruction,h16,h17,h18,Bind.bind,Except.bind,pure,Except.pure]
        rfl)
  have pick : tag (check div) =
      (if div then DigitPass.compare else DigitPass.measure) := by cases div <;> rfl
  rw [pick] at loop
  simp only [divShortQuotient,shortCode]
  apply instructions_append
  · apply instructions_append
    · apply instructions_append <;>
        simp only [normalizedTop,limbAddress,List.cons_append,List.nil_append,instructions,
          instruction,h0,h1,h2,h3,h4,h16,h17,h18,h19,h20,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
    · simp only [instructions,instruction,h2,h3,h10,h11,h16,h17,h18,loop,Bind.bind,
        Except.bind,pure,Except.pure]
      rfl
  · have make := H.makeAt
    have big := H.bigAt
    cases div
    · simp only [endCode,Bool.false_eq_true,↓reduceIte,remainderCode,largeCode,
        show retype = [.extendUI32,.wrapI64] ++ [.ret] from rfl,← List.append_assoc]
      apply instructions_append
      · apply instructions_append
        · apply instructions_append
          · apply instructions_append _ (adapted sm false labels .write)
            simp only [allocateNaturalLimbs,returnNatural64,asNaturalObject,List.cons_append,
            List.nil_append,instructions,instruction,h0,h1,h9,h11,h13,h16,h20,big,make,
            Bind.bind,Except.bind,pure,Except.pure]
            rfl
          · simp only [instructions,instruction,h13,Bind.bind,Except.bind,pure,Except.pure]
        · simp only [asNaturalObject,instructions,instruction,Bind.bind,Except.bind,pure,Except.pure]
      · simp only [instructions,
          instruction,Bind.bind,Except.bind,pure,Except.pure]
    · simp only [↓reduceIte,returnNatural64,asNaturalObject,List.cons_append,List.nil_append,
        instructions,instruction,h16,make,Bind.bind,Except.bind,pure,Except.pure]
      rfl

end FirTalos.Binary.NatDivShort
