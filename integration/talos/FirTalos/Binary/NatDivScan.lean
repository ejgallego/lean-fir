import FirTalos.Binary.NatDivWord

/-! # The two outer word loops and their adaptation -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivScan
open Wasm FirTalos.Binary.NatDivTransfer
open private divScanWords divTopWord divScanWord divUndoBit divMultiStep divLocal limbAddress
  leftParam rightParam rightCountLocal indexLocal comparisonLocal bitIndexLocal rawLocal divAddrLocal
  divB64Local divRem64Local divCur64Local divTmp64Local divAux64Local partIndexLocal
  limbIndexLocal partCountLocal wordLocal from Fir.Wasm.Emit.ResidentNatArithmetic

def address : Program := [.localGet 0, .const 32, .add, .localGet 6, .const 3, .shl, .add]
def load : Program := address ++ [.load64 0, .localSet 20]
def save : Program := address ++ [.localGet 20, .store64 0]

def top : Program := [.localGet 6, .localGet 8, .eq]
def readTop : Program := [.localGet 10, .extendUI32, .constI64 32, .shlI64, .localGet 11,
  .extendUI32, .orI64, .localSet 20]
def saveTop : Program := [.localGet 20, .wrapI64, .localSet 11, .localGet 20,
  .constI64 32, .shrUI64, .wrapI64, .localSet 10]

def start (u : Bool) : Program := top ++ [.iff 0 0 (if u then readTop else []) load]

def finish (u : Bool) : Program :=
  top ++ (if u then
    [.iff 0 0 [] (save ++ [.localGet 6, .const 1, .add, .localSet 6, .br 1])]
   else
    [.iff 0 0 saveTop save, .localGet 6, .iff 0 0 [.localGet 6, .const 1, .sub, .localSet 6, .br 1] []])

def word (u : Bool) : Program := [.const 64, .localSet 7, .loop 0 0 (NatDivBit.body u)]

def body (u : Bool) : Program := start u ++ (word u ++ finish u)

def scan (u : Bool) : Program :=
  [if u then .const 0 else .localGet 8, .localSet 6, .loop 0 0 (body u)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem adapted (sm : Fir.Wasm.Module) (q u : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels (divScanWords u) = .ok (scan u) := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have h0 : findFVar? loc leftParam = some 0 := by unfold loc; cases q <;> decide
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
  have h6 : findFVar? loc partIndexLocal = some 6 := by unfold loc; cases q <;> decide
  have h8 : findFVar? loc limbIndexLocal = some 8 := by unfold loc; cases q <;> decide
  have h10 : findFVar? loc partCountLocal = some 10 := by unfold loc; cases q <;> decide
  have h11 : findFVar? loc wordLocal = some 11 := by unfold loc; cases q <;> decide
  unfold loc at h0 h1 h3 h4 h5 h7 h12 h14 h16 h17 h18 h19 h20 h6 h8 h10 h11
  cases u <;>
    simp only [divScanWords, divTopWord, divScanWord, divUndoBit, divMultiStep, limbAddress,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, instructions, instruction,
      h0, h1, h3, h4, h5, h7, h12, h14, h16, h17, h18, h19, h20, h6, h8, h10, h11,
      Bind.bind, Except.bind, pure, Except.pure] <;> rfl

end FirTalos.Binary.NatDivScan
