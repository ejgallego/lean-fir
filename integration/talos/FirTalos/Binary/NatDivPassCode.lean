import FirTalos.Binary.NatDivMultiply

/-! # Exact Talos code for the three digit passes -/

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


open private DigitPass divDigitPass divLocal limbAddress leftParam rightParam indexLocal countLocal
  wordLocal divOutLocal divB64Local divCur64Local divTmp64Local from Fir.Wasm.Emit.ResidentNatArithmetic

open private DigitPass.compare DigitPass.measure DigitPass.write from Fir.Wasm.Emit.ResidentNatArithmetic

inductive Mode where
  | compare
  | measure
  | write

def tag : Mode → DigitPass
  | .compare => DigitPass.compare
  | .measure => DigitPass.measure
  | .write => DigitPass.write

def collect : Mode → Program
  | .compare => []
  | .measure => [.localGet 19,.wrapI64,.const 4294967295,.ne,
    .iff 0 0 [.localGet 4,.const 1,.shrU,.const 1,.add,.localSet 9] []]
  | .write => address 13 ++ [.localGet 19,.wrapI64,.const 4294967295,.xor,.store32 0]

def advance : Program :=
  [.localGet 4,.const 1,.add,.localSet 4,.localGet 4,.localGet 11,.ltU,.iff 0 0 [.br 1] []]

def step (p : Mode) := multiply ++ (collect p ++ advance)

def clear : Mode → Program
  | .measure => [.const 0,.localSet 9]
  | _ => []

def runPass (p : Mode) : Program :=
  [.const 0,.localSet 4,.constI64 0,.localSet 18] ++ clear p ++ [.loop 0 0 (step p)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) (p : Mode) :
    instructions sm (worker q) labels (divDigitPass (tag p)) = .ok (runPass p) := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have h0 : findFVar? loc leftParam = some 0 := by unfold loc; cases q <;> decide
  have h1 : findFVar? loc rightParam = some 1 := by unfold loc; cases q <;> decide
  have h2 : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have h3 : findFVar? loc countLocal = some 9 := by unfold loc; cases q <;> decide
  have h4 : findFVar? loc wordLocal = some 11 := by unfold loc; cases q <;> decide
  have h5 : findFVar? loc divOutLocal = some 13 := by unfold loc; cases q <;> decide
  have h6 : findFVar? loc divB64Local = some 16 := by unfold loc; cases q <;> decide
  have h7 : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have h8 : findFVar? loc divTmp64Local = some 19 := by unfold loc; cases q <;> decide
  unfold loc at h0 h1 h2 h3 h4 h5 h6 h7 h8
  cases p <;> simp only [tag,divDigitPass,limbAddress,List.cons_append,List.nil_append,
    instructions,instruction,h0,h1,h2,h3,h4,h5,h6,h7,h8,Bind.bind,Except.bind,pure,Except.pure]
  all_goals rfl

end FirTalos.Binary.NatDivShort
