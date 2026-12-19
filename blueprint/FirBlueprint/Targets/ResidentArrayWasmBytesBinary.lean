import FirBlueprint.Targets.WasmDecoderEquations
import FirBlueprint.Targets.NameSpelling
import FirBlueprint.Targets.ClosedBinary
import FirBlueprint.Targets.ResidentArrayWasmBytesModule

/-! Exact encoder and decoder certificates for the resident Array fixture. -/

namespace FirBlueprint.Targets.ResidentArrayWasmBytes

open Lean Fir.Wasm Fir.Wasm.Emit WasmBinaryDecoder

set_option maxRecDepth 8192
set_option pp.maxSteps 250

/-- Production bytes for the linked size and indexed-read exports. -/
def bytes : ByteArray := by
  run_tac
    let .ok binary := encodeValidated linked | throwError "could not encode resident Array fixture"
    let octets := toExpr binary.data.toList
    let array := mkApp2 (mkConst ``List.toArray [Level.zero]) (mkConst ``UInt8) octets
    (← Elab.Tactic.getMainGoal).assign (mkApp (mkConst ``ByteArray.mk) array)

/-- The executable Wasm module parsed from the production bytes. -/
def decoded : Wasm.Module := by
  run_tac
    let .ok m := decodeWasmModule bytes | throwError "could not decode the resident Array binary"
    let term ← ofExcept <| Parser.runParserCategory (← getEnv) `term ((repr m).pretty 1000000)
    let witness ← Elab.Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    (← Elab.Tactic.getMainGoal).assign (← instantiateMVars witness)

open FirBlueprint.Targets.NameSpelling
attribute [local cbv_eval] toString_eval

section Encode

open private buildEncodeIndex buildLocalIndex EncodeIndex.mk EncodeIndex.callTargets
  EncodeIndex.functionTargets from Fir.Wasm.Emit.Binary
open FirBlueprint.Targets.BinaryRoundTrip.ClosedBinary
open private encodeInstructions_cons concat_cons encodeValidated_sections emittedSections emittedChoices
  from FirBlueprint.Targets.BinaryRoundTrip
open private encodeFunctionBody from Fir.Wasm.Emit.Binary
attribute [local cbv_eval] appendBytes

attribute [local cbv_eval] List.toList_toArray List.size_toArray
  encodeInstructions_cons concat_cons
attribute [local cbv_eval ←] Array.foldl_toList
attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity buildEncodeIndex buildLocalIndex
attribute [local cbv_eval] Std.HashMap.get?_emptyWithCapacity Std.HashMap.get?_insert
  Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert Std.HashMap.getElem?_insertIfNew
  Std.HashMap.contains_emptyWithCapacity Std.HashMap.contains_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashSet.contains_insert

-- Keep the module itself shared during instruction encoding. Reduce only
-- the projections actually inspected by the encoder and stack checker.
private def functions : Array Function := by
  run_tac (← Elab.Tactic.getMainGoal).assign (toExpr linked.functions)

attribute [local cbv_opaque] linked

@[local cbv_eval] private theorem linkedFunctions : linked.functions = functions := rfl
@[local cbv_eval] private theorem linkedImports : linked.imports = #[] := rfl
@[local cbv_eval] private theorem linkedExports : linked.exports = #[sizeEntry, readEntry] := rfl
@[local cbv_eval] private theorem linkedInitializers : linked.initializers = #[] := rfl
@[local cbv_eval] private theorem linkedOperations : linked.runtimeOperations = #[] := rfl
@[local cbv_eval] private theorem linkedDispatch : linked.closureDispatch = #[] := rfl
@[local cbv_eval] private theorem linkedDescriptors : linked.closureDescriptors = #[] := rfl
@[local cbv_eval] private theorem linkedMemory : linked.memory = some ResidentRuntime.residentMemory := rfl
@[local cbv_eval] private theorem linkedData : linked.dataSegments = #[] := rfl
@[local cbv_eval] private theorem linkedGlobals :
    linked.globals = #[{ kind := .uint32, init := .i32 (UInt32.ofNat Fir.Wasm.Concrete.heapBase) }] := rfl

private theorem distinct : (linked.functions.toList.map Function.name).Nodup := by
  apply of_decide_eq_true
  cbv

private def calls : Std.HashMap CallTarget Nat := EncodeIndex.callTargets (buildEncodeIndex linked)
private def names : Std.HashMap Name Nat := EncodeIndex.functionTargets (buildEncodeIndex linked)

attribute [local cbv_opaque] calls names

@[local cbv_eval] private theorem encodeIndex :
    buildEncodeIndex linked = EncodeIndex.mk calls names := rfl

@[local cbv_eval] private theorem lookupCall (target : CallTarget) :
    calls.get? target = FirTalos.callIndex? linked target :=
  (closedLookups linked rfl distinct).1 target

@[local cbv_eval] private theorem lookupExport (name : Name) :
    names.get? name = linked.functions.findIdx? (·.name == name) :=
  (closedLookups linked rfl distinct).2 name

@[local cbv_eval] private theorem lookupLocal (f : Function) (name : Name) :
    (buildLocalIndex f).get? name = FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨name⟩ :=
  localLookup f ⟨name⟩

-- Check one function at a time before assembling the section frame.
private def codeRows : List Bytes := by
  run_tac
    let .ok rows := linked.functions.toList.mapM
        (encodeFunctionBody linked linked.checkIndex (buildEncodeIndex linked)) |
      throwError "could not encode Array function rows"
    (← Elab.Tactic.getMainGoal).assign (toExpr rows)

set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 10000000 in
private theorem encodedRows :
    linked.functions.toList.mapM
        (encodeFunctionBody linked linked.checkIndex (buildEncodeIndex linked)) = .ok codeRows := by
  apply checkedRows
  repeat' apply List.Forall₂.cons
  all_goals first | exact .nil | as_aux_lemma => cbv

set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 10000000 in
theorem encoded : encodeValidated linked = .ok bytes := by
  rw [encodeValidated_sections]
  unfold emittedSections emittedChoices
  dsimp only
  rw [encodedRows]
  cbv

end Encode

section Decode

open FirBlueprint.Targets.WasmDecoderEquations
open private decodeInstr_unreachable decodeInstr_ret decodeInstr_i32
  from FirBlueprint.Targets.BinaryRoundTrip

attribute [local cbv_opaque] decodeInstr
attribute [local cbv_eval] decodeInstr_unreachable decodeInstr_ret decodeInstr_i32
  decodeInstr_eqz decodeInstr_eq decodeInstr_ne decodeInstr_ltU
  decodeInstr_add decodeInstr_sub decodeInstr_mul decodeInstr_and decodeInstr_shrU
  decodeInstr_orI64 decodeInstr_shlI64 decodeInstr_wrapI64 decodeInstr_extendUI32
  decodeInstr_br decodeInstr_call decodeInstr_localGet decodeInstr_localSet
  decodeInstr_globalGet decodeInstr_globalSet decodeInstr_load32 decodeInstr_store32
  decodeInstr_constI64 decodeInstr_memorySize decodeInstr_memoryGrow

attribute [local cbv_eval] decodeInstr_brIf decodeInstr_load64 decodeInstr_store64
  decodeInstr_gtU decodeInstr_leU decodeInstr_geU decodeInstr_or decodeInstr_shl
  decodeInstr_drop

set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 10000000 in
theorem decodedFromProduction : decodeWasmModule bytes = .ok decoded := by
  cbv

end Decode

theorem wasmHeader : bytes.extract 0 8 = ByteArray.mk header := by cbv

theorem zeroImports : decoded.imports = [] := rfl

theorem exported : decoded.findExport sizeEntry.toString = some 0 ∧
    decoded.findExport readEntry.toString = some 1 := by
  constructor <;> cbv

end FirBlueprint.Targets.ResidentArrayWasmBytes
