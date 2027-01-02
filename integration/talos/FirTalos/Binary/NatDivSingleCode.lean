import FirTalos.Binary.NatDivChoose

/-! # Decoding both single-limb worker arms -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivSingle

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.NatDivEuclid
open FirTalos.Linking
open FirTalos.Binary.LinkerNatArith (NaturalRep)

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st next : Store Unit} {m : Mem}
  {a b : Word32} {x y i j k z : Nat} {div : Bool} {out : UInt32}
  {Q : Assertion Unit} {rest : Program} {start g : Nat} {host : Store Host} {t : MemoryState}

open FirTalos.ResidentArrayReads (instructions_append)
open private divSingleLimbBody divReturnFreshLeft returnImmediate loadNaturalLimb divLoadDigit32
  divLocal limbAddress returnNatural64 allocateNaturalLimbs asNaturalObject
  leftParam rightParam leftCountLocal indexLocal partIndexLocal bitIndexLocal limbIndexLocal
  wordLocal divB64Local divRem64Local divCur64Local divTmp64Local divAux64Local
  quotientLocal divQCountLocal divQ64Local from Fir.Wasm.Emit.ResidentNatArithmetic

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem adapted (H : Makers sm n g) (div : Bool) :
    instructions sm (worker div) [none] (divSingleLimbBody div) =
      .ok (body div H.make H.big) := by
  let loc := (worker div).params.toList ++ (worker div).locals.toList
  have h0 : findFVar? loc leftParam = some 0 := by unfold loc; cases div <;> decide
  have h1 : findFVar? loc rightParam = some 1 := by unfold loc; cases div <;> decide
  have h2 : findFVar? loc leftCountLocal = some 2 := by unfold loc; cases div <;> decide
  have h4 : findFVar? loc indexLocal = some 4 := by unfold loc; cases div <;> decide
  have h6 : findFVar? loc partIndexLocal = some 6 := by unfold loc; cases div <;> decide
  have h7 : findFVar? loc bitIndexLocal = some 7 := by unfold loc; cases div <;> decide
  have h8 : findFVar? loc limbIndexLocal = some 8 := by unfold loc; cases div <;> decide
  have h11 : findFVar? loc wordLocal = some 11 := by unfold loc; cases div <;> decide
  have h16 : findFVar? loc divB64Local = some 16 := by unfold loc; cases div <;> decide
  have h17 : findFVar? loc divRem64Local = some 17 := by unfold loc; cases div <;> decide
  have h18 : findFVar? loc divCur64Local = some 18 := by unfold loc; cases div <;> decide
  have h19 : findFVar? loc divTmp64Local = some 19 := by unfold loc; cases div <;> decide
  have h20 : findFVar? loc divAux64Local = some 20 := by unfold loc; cases div <;> decide
  unfold loc at h0 h1 h2 h4 h6 h7 h8 h11 h16 h17 h18 h19 h20
  have make := H.makeAt
  have big := H.bigAt
  have copy := NatDivFresh.adapted sm true [none,none] big "copyOne" (by decide)
  unfold divSingleLimbBody body
  apply instructions_append
  · apply instructions_append
    · apply instructions_append
      · cases div <;> simp only [↓reduceIte,Bool.false_eq_true,returnImmediate,instructions,
          instruction,h1,h4,copy,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
      · simp only [loadNaturalLimb,limbAddress,List.cons_append,List.nil_append,instructions,
          instruction,h1,h4,h16,Bind.bind,Except.bind,pure,Except.pure]
        rfl
    · cases div
      · simp only [Bool.false_eq_true,↓reduceIte,instructions]
        rfl
      · have out : findFVar? ((worker true).params.toList ++ (worker true).locals.toList)
            quotientLocal = some 21 := by decide
        have cnt : findFVar? ((worker true).params.toList ++ (worker true).locals.toList)
            divQCountLocal = some 22 := by decide
        have reg : findFVar? ((worker true).params.toList ++ (worker true).locals.toList)
            divQ64Local = some 23 := by decide
        simp only [↓reduceIte,loadNaturalLimb,limbAddress,allocateNaturalLimbs,List.cons_append,
          List.nil_append,instructions,instruction,h0,h2,h4,h16,h17,out,cnt,reg,big,
          Bind.bind,Except.bind,pure,Except.pure]
        rfl
  · have out : findFVar? ((worker true).params.toList ++ (worker true).locals.toList)
        quotientLocal = some 21 := by decide
    have cnt : findFVar? ((worker true).params.toList ++ (worker true).locals.toList)
        divQCountLocal = some 22 := by decide
    have reg : findFVar? ((worker true).params.toList ++ (worker true).locals.toList)
        divQ64Local = some 23 := by decide
    cases div <;> simp only [Bool.false_eq_true,↓reduceIte,loadNaturalLimb,divLoadDigit32,
      limbAddress,returnNatural64,asNaturalObject,List.cons_append,List.nil_append,
      instructions,instruction,h0,h2,h6,h7,h8,h11,h16,h17,h18,h19,h20,out,cnt,reg,make,
      Bind.bind,Except.bind,pure,Except.pure] <;> rfl

end FirTalos.Binary.NatDivSingle
