import FirBlueprint.Targets.ResidentArrayWasmBytesBinary

/-! Production lowering and resident linking for the Float and UInt64 round trips. -/

namespace FirBlueprint.Targets.ResidentFloatWasmBytes

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Emit
open LCNF.ImpureType (float object uint64)

def addEntry : Name := `floatAddRoundTrip
def mulEntry : Name := `floatMulRoundTrip
def floatEntry : Name := `floatRoundTrip
def uint64Entry : Name := `uint64RoundTrip

private def param (id : Name) (ty : Expr) : LCNF.Param .impure :=
  { fvarId := ⟨id⟩, binderName := id, type := ty, borrow := false }

private def decl (name : Name) (params : Array (LCNF.Param .impure)) (ty : Expr)
    (value : LCNF.DeclValue .impure) : LCNF.Decl .impure :=
  { name, params, type := ty, value, inlineAttr? := none, levelParams := [] }

private def bindValue (id : Name) (ty : Expr) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨id⟩, binderName := id, type := ty, value } tail

private def roundTrip (ty : Expr) (input : FVarId) : LCNF.Code .impure :=
  bindValue `boxed object (.box ty input) <|
  bindValue `unboxed ty (.unbox ⟨`boxed⟩) <|
  .return ⟨`unboxed⟩

private def binaryParams : Array (LCNF.Param .impure) := #[param `lhs float, param `rhs float]

private def arithmetic (entry operation : Name) : LCNF.Decl .impure :=
  decl entry binaryParams float (.code <|
    bindValue `result float (.fap operation #[.fvar ⟨`lhs⟩, .fvar ⟨`rhs⟩]) <|
    roundTrip float ⟨`result⟩)

private def declarations : List (LCNF.Decl .impure) :=
  [arithmetic addEntry `Float.add, arithmetic mulEntry `Float.mul,
    decl floatEntry #[param `input float] float (.code (roundTrip float ⟨`input⟩)),
    decl uint64Entry #[param `input uint64] uint64 (.code (roundTrip uint64 ⟨`input⟩)),
    decl `Float.add binaryParams float (.extern { entries := [] }),
    decl `Float.mul binaryParams float (.extern { entries := [] })]

/-- Four impure LCNF entry points covering binary64 arithmetic and both box families. -/
def program : Fir.LeanIR.ImpureProgram := ⟨declarations.toArray⟩

def policy : ResidentLinker.Policy := {
  steps := #[.allocator, .scalarBoxesAvailable, .floatAvailable] }

open private toString_eval moduleValidOfRows from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private validateRows from FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesModule

attribute [local cbv_eval] toString_eval
attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashMap.getD_emptyWithCapacity Std.HashMap.getD_insert
  Std.HashMap.get?_emptyWithCapacity Std.HashMap.get?_insert
  Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert
  Std.HashMap.contains_emptyWithCapacity Std.HashMap.contains_insert
  Std.HashMap.getElem?_insertIfNew Std.HashMap.contains_insertIfNew
  Std.HashSet.contains_emptyWithCapacity Std.HashSet.contains_insert

set_option maxRecDepth 8192
set_option pp.maxSteps 350
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 6000000

-- Quote lowering and link results. The equations below certify lowering and validation.
def symbolic : Fir.Wasm.Module := by
  run_tac
    let .ok m := lowerSupported program | throwError "could not lower Float fixture"
    (← Elab.Tactic.getMainGoal).assign (toExpr m)

/-- The production linker's executable result, quoted for kernel checking of
subsequent stages. The Float installer's partial traversals are opaque to Lean's
kernel, so this definition supplies the witness used by the downstream proofs. -/
def linked : Fir.Wasm.Module := by
  run_tac
    match ResidentLinker.linkModule policy symbolic with
    | .error error => throwError "could not link Float fixture: {repr error}"
    | .ok m => (← Elab.Tactic.getMainGoal).assign (toExpr m)

theorem lowered : lowerSupported program = .ok symbolic := by cbv

theorem valid : validateModule linked = .ok () := by
  refine moduleValidOfRows _ (by cbv) (by cbv) (validateRows _ _ ?_)
  intro f h
  simp only [linked, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' rcases h with rfl | h
  all_goals as_aux_lemma => cbv

end FirBlueprint.Targets.ResidentFloatWasmBytes
