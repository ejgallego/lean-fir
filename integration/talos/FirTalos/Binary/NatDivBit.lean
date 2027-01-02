import FirTalos.Binary.NatDivUpdate
import FirTalos.Binary.NatDivCompareLoop
import FirTalos.Binary.NatDivRightLoop

/-! # The complete adapted bit loops for both division helpers -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivBit
open Wasm FirTalos.Binary.NatDivTransfer FirTalos.Binary.NatDivUpdate
open private divScanWord divUndoBit divMultiStep divLocal limbAddress
  rightParam rightCountLocal indexLocal comparisonLocal bitIndexLocal rawLocal divAddrLocal
  divB64Local divRem64Local divCur64Local divTmp64Local divAux64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

def forward : Program :=
  [.localGet 20, .constI64 63, .shrUI64, .localSet 17, .const 0, .localSet 4,
   .block 0 0 [.loop 0 0 NatDivLeftLoop.body],
   .const 1, .localSet 5, .localGet 17, .eqzI64,
   .iff 0 0 [.localGet 3, .localSet 4, .block 0 0 [.loop 0 0 NatDivCompareLoop.body]] [],
   .localGet 5,
   .iff 0 0 [.constI64 0, .localSet 17, .const 0, .localSet 4, .block 0 0 [.loop 0 0 subBody]] [],
   .localGet 20, .constI64 1, .shlI64, .localGet 5, .extendUI32, .orI64, .localSet 20]

def backward : Program :=
  [.constI64 0, .localSet 17, .localGet 20, .constI64 1, .andI64, .eqzI64,
   .iff 0 0 [] [.const 0, .localSet 4, .loop 0 0 addBody],
   .localGet 3, .localSet 4, .loop 0 0 NatDivRightLoop.body,
   .localGet 20, .constI64 1, .shrUI64, .localGet 17, .constI64 63, .shlI64, .orI64,
   .localSet 20]

def body (undo : Bool) : Program :=
  (if undo then backward else forward) ++
  [.localGet 7, .const 1, .sub, .localSet 7, .localGet 7, .iff 0 0 [.br 1] []]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem adapted (sm : Fir.Wasm.Module) (q undo : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels (divScanWord undo) =
      .ok [.const 64, .localSet 7, .loop 0 0 (body undo)] := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have h1 : findFVar? loc rightParam = some 1 := by unfold loc; cases q <;> decide
  have h3 : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  have h4 : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have h5 : findFVar? loc comparisonLocal = some 5 := by unfold loc; cases q <;> decide
  have h7 : findFVar? loc bitIndexLocal = some 7 := by unfold loc; cases q <;> decide
  have h12 : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have h14 : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have h16 : findFVar? loc divB64Local = some 16 := by unfold loc; cases q <;> decide
  have h17 : findFVar? loc divRem64Local = some 17 := by unfold loc; cases q <;> decide
  have h18 : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have h19 : findFVar? loc divTmp64Local = some 19 := by unfold loc; cases q <;> decide
  have h20 : findFVar? loc divAux64Local = some 20 := by unfold loc; cases q <;> decide
  unfold loc at h1 h3 h4 h5 h7 h12 h14 h16 h17 h18 h19 h20
  cases undo <;>
    simp only [divScanWord, divUndoBit, divMultiStep, limbAddress, Bool.false_eq_true,
      ↓reduceIte, List.cons_append, List.nil_append, instructions, instruction,
      h1, h3, h4, h5, h7, h12, h14, h16, h17, h18, h19, h20, Bind.bind, Except.bind, pure, Except.pure] <;> rfl

end FirTalos.Binary.NatDivBit
