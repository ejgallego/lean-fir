import FirBlueprint.Targets.ResidentFloatWasmBytesModule

/-! Exact adaptation, encoding, and decoding certificates for the resident Float fixture. -/

namespace FirBlueprint.Targets.ResidentFloatWasmBytes

open Lean Fir.Wasm Fir.Wasm.Emit WasmBinaryDecoder

open private toString_eval from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private checkedRows from FirBlueprint.Targets.ResidentArrayWasmBytesBinary

attribute [local cbv_eval] toString_eval

set_option maxRecDepth 8192
set_option pp.maxSteps 350
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 10000000

private def physical : Wasm.Module := by
  run_tac
    let .ok result := FirTalos.adapt linked | throwError "could not adapt Float fixture"
    let term ← ofExcept <| Parser.runParserCategory (← getEnv) `term
      ((repr result.wasmModule).pretty 1000000)
    let witness ← Elab.Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    (← Elab.Tactic.getMainGoal).assign (← instantiateMVars witness)

def adapted : FirTalos.AdaptedModule := {
  wasmModule := physical
  sourceMap := {
    functionOrigins := linked.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      linked.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }

private theorem adaptedRows :
    List.Forall₂ (fun f g => FirTalos.function linked f = .ok g)
      linked.functions.toList physical.funcs := by
  repeat' apply List.Forall₂.cons
  all_goals first | exact .nil | as_aux_lemma => cbv

private theorem physicalValid : physical.validate = .ok () := by cbv

theorem adaptedByProduction : FirTalos.adapt linked = .ok adapted := by
  have layout : ({
    funcs := physical.funcs
    imports := linked.imports.toList.map FirTalos.importDecl
    exports := linked.exports.toList.filterMap fun name =>
      (linked.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := linked.imports.size + index }
    memory := linked.memory.map fun mem =>
      { pagesMin := mem.pagesMin, pagesMax := mem.pagesMax,
        data := linked.dataSegments.toList.map FirTalos.dataSegment }
    memoryExports := linked.memory.toList.filterMap fun mem => mem.exportName.map fun name => (name, 0)
    globals := FirTalos.globalDecls linked } : Wasm.Module) = physical := by cbv
  simp only [FirTalos.adapt, valid, checkedRows adaptedRows,
    Bind.bind, Except.bind, pure, Except.pure, layout, physicalValid]
  rfl

/-- The bytes emitted by FIR's production encoder. -/
def bytes : ByteArray := by
  run_tac
    let .ok binary := encodeValidated linked | throwError "could not encode Float fixture"
    let octets := toExpr binary.data.toList
    let array := mkApp2 (mkConst ``List.toArray [Level.zero]) (mkConst ``UInt8) octets
    (← Elab.Tactic.getMainGoal).assign (mkApp (mkConst ``ByteArray.mk) array)

/-- Talos executable module obtained by decoding the production bytes. -/
def decoded : Wasm.Module := by
  run_tac
    let .ok m := decodeWasmModule bytes | throwError "could not decode Float binary"
    let term ← ofExcept <| Parser.runParserCategory (← getEnv) `term ((repr m).pretty 1000000)
    let witness ← Elab.Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    (← Elab.Tactic.getMainGoal).assign (← instantiateMVars witness)

section Encode

open private buildEncodeIndex buildLocalIndex EncodeIndex.mk EncodeIndex.callTargets
  EncodeIndex.functionTargets encodeFunctionBody from Fir.Wasm.Emit.Binary
open private closedLookups localLookup from FirBlueprint.Targets.BinaryRoundTripUnconditional
open private encodeInstructions_cons concat_cons encodeValidated_sections emittedSections emittedChoices
  from FirBlueprint.Targets.BinaryRoundTrip
open private appendBytes from FirBlueprint.Targets.ResidentArrayWasmBytesBinary

attribute [local cbv_eval] appendBytes List.toList_toArray List.size_toArray
  encodeInstructions_cons concat_cons
attribute [local cbv_eval ←] Array.foldl_toList
attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity buildEncodeIndex buildLocalIndex
attribute [local cbv_eval] Std.HashMap.get?_emptyWithCapacity Std.HashMap.get?_insert
  Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert Std.HashMap.getElem?_insertIfNew
  Std.HashMap.contains_emptyWithCapacity Std.HashMap.contains_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashSet.contains_insert

-- Keep the quoted image shared across the individual function-row checks.
private def functions : Array Fir.Wasm.Function := by
  run_tac (← Elab.Tactic.getMainGoal).assign (toExpr linked.functions)

private def exports : Array Name := by
  run_tac (← Elab.Tactic.getMainGoal).assign (toExpr linked.exports)

attribute [local cbv_opaque] linked
@[local cbv_eval] private theorem linkedFunctions : linked.functions = functions := rfl
@[local cbv_eval] private theorem linkedImports : linked.imports = #[] := rfl
@[local cbv_eval] private theorem linkedExports : linked.exports = exports := rfl
@[local cbv_eval] private theorem linkedInitializers : linked.initializers = #[] := rfl
@[local cbv_eval] private theorem linkedOperations : linked.runtimeOperations = #[] := rfl
@[local cbv_eval] private theorem linkedDispatch : linked.closureDispatch = #[] := rfl
@[local cbv_eval] private theorem linkedDescriptors : linked.closureDescriptors = #[] := rfl
@[local cbv_eval] private theorem linkedMemory :
    linked.memory = some ResidentRuntime.residentMemory := rfl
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

private def codeRows : List Bytes := by
  run_tac
    let .ok rows := linked.functions.toList.mapM
        (encodeFunctionBody linked linked.checkIndex (buildEncodeIndex linked)) |
      throwError "could not encode Float function rows"
    (← Elab.Tactic.getMainGoal).assign (toExpr rows)

private theorem encodedRows :
    linked.functions.toList.mapM
        (encodeFunctionBody linked linked.checkIndex (buildEncodeIndex linked)) = .ok codeRows := by
  apply checkedRows
  repeat' apply List.Forall₂.cons
  all_goals first | exact .nil | as_aux_lemma => cbv

theorem encoded : encodeValidated linked = .ok bytes := by
  rw [encodeValidated_sections]
  unfold emittedSections emittedChoices
  dsimp only
  rw [encodedRows]
  cbv

end Encode

section Decode

open private decodeInstr_unreachable decodeInstr_ret decodeInstr_i32 decodeInstr_load8U
  from FirBlueprint.Targets.BinaryRoundTrip
open private decodeInstr_eqz decodeInstr_eq decodeInstr_ne decodeInstr_ltU
  decodeInstr_add decodeInstr_sub decodeInstr_mul decodeInstr_and decodeInstr_shrU
  decodeInstr_orI64 decodeInstr_shlI64 decodeInstr_wrapI64 decodeInstr_extendUI32
  decodeInstr_br decodeInstr_call decodeInstr_localGet decodeInstr_localSet
  decodeInstr_globalGet decodeInstr_globalSet decodeInstr_load32 decodeInstr_store32
  decodeInstr_constI64 decodeInstr_memorySize decodeInstr_memoryGrow
  from FirBlueprint.Targets.BinaryRoundTripUnconditional
open private decodeInstr_brIf decodeInstr_load64 decodeInstr_store64 decodeInstr_gtU
  decodeInstr_leU decodeInstr_geU decodeInstr_or decodeInstr_shl decodeInstr_drop
  from FirBlueprint.Targets.ResidentArrayWasmBytesBinary

attribute [local cbv_opaque] decodeInstr
attribute [local cbv_eval] decodeInstr_unreachable decodeInstr_ret decodeInstr_i32 decodeInstr_load8U
  decodeInstr_eqz decodeInstr_eq decodeInstr_ne decodeInstr_ltU
  decodeInstr_add decodeInstr_sub decodeInstr_mul decodeInstr_and decodeInstr_shrU
  decodeInstr_orI64 decodeInstr_shlI64 decodeInstr_wrapI64 decodeInstr_extendUI32
  decodeInstr_br decodeInstr_call decodeInstr_localGet decodeInstr_localSet
  decodeInstr_globalGet decodeInstr_globalSet decodeInstr_load32 decodeInstr_store32
  decodeInstr_constI64 decodeInstr_memorySize decodeInstr_memoryGrow
  decodeInstr_brIf decodeInstr_load64 decodeInstr_store64 decodeInstr_gtU
  decodeInstr_leU decodeInstr_geU decodeInstr_or decodeInstr_shl decodeInstr_drop

open private readMemArg from FirBlueprint.Targets.WasmBinaryDecoder

@[local cbv_eval] private theorem decodeInstr_store8 (input : List UInt8) :
    decodeInstr 0x3a input = (Wasm.Instruction.store8 <$> readMemArg) input := rfl

@[local cbv_eval] private theorem decodeInstr_store16 (input : List UInt8) :
    decodeInstr 0x3b input = (Wasm.Instruction.store16 <$> readMemArg) input := rfl

@[local cbv_eval] private theorem decodeInstr_f64Add (input : List UInt8) :
    decodeInstr 0xa0 input = .ok (.f64Add, input) := rfl

@[local cbv_eval] private theorem decodeInstr_f64Mul (input : List UInt8) :
    decodeInstr 0xa2 input = .ok (.f64Mul, input) := rfl

@[local cbv_eval] private theorem decodeInstr_i64ReinterpretF64 (input : List UInt8) :
    decodeInstr 0xbd input = .ok (.i64ReinterpretF64, input) := rfl

@[local cbv_eval] private theorem decodeInstr_f64ReinterpretI64 (input : List UInt8) :
    decodeInstr 0xbf input = .ok (.f64ReinterpretI64, input) := rfl

theorem decodedFromProduction : decodeWasmModule bytes = .ok decoded := by cbv

end Decode

/-- Kernel certificates for source lowering and for the stages from the
quoted resident image through decoding. The image is generated by the
executable production linker during elaboration. -/
theorem residentFloatBinaryStages :
    lowerSupported program = .ok symbolic ∧
    validateModule linked = .ok () ∧
    FirTalos.adapt linked = .ok adapted ∧
    encodeValidated linked = .ok bytes ∧
    bytes.extract 0 8 = ByteArray.mk header ∧
    decodeWasmModule bytes = .ok decoded ∧
    adapted.wasmModule.imports = [] ∧ decoded.imports = [] :=
  ⟨lowered, valid, adaptedByProduction, encoded, by cbv,
    decodedFromProduction, rfl, rfl⟩

end FirBlueprint.Targets.ResidentFloatWasmBytes
