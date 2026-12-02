import FirBlueprint.Targets.BinaryRoundTrip
import FirBlueprint.Targets.NatAddResidentLinkedUnconditional

set_option autoImplicit false

namespace FirBlueprint.Targets.BinaryRoundTrip

open WasmBinaryDecoder

open Lean Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Correctness
open FirTalos.Concrete (Host)
open private validationExternals from Fir.Validation.LCNF
open private linkedCandidate linkedByProduction validated_symbolicNatAdd toString_eval
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private inlineBoxImmediate from FirBlueprint.Targets.NatAddResidentLinked

-- Capture the executable encoder output as constructor data. The kernel
-- checks decoding and execution of this byte witness.
set_option maxRecDepth 8192 in
private def natAddBytes : ByteArray := by
  run_tac
    let program ← Fir.Compiler.Lcnf.Reify.readDefinition ``natAddProgram
    let .ok symbolic := lowerSupported program | throwError "Nat.add lowering failed"
    let .ok linked := ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic
      | throwError "Nat.add resident linking failed"
    let .ok bytes := Fir.Wasm.Emit.encodeValidated linked | throwError "Nat.add encoding failed"
    let list ← Meta.mkListLit (mkConst ``UInt8) (bytes.data.toList.map toExpr)
    let array := mkApp2 (mkConst ``List.toArray [Level.zero]) (mkConst ``UInt8) list
    (← Elab.Tactic.getMainGoal).assign (mkApp (mkConst ``ByteArray.mk) array)

set_option maxRecDepth 8192 in
private def natAddDecoded : Wasm.Module := by
  run_tac
    let .ok decoded := decodeWasmModule natAddBytes | throwError "Nat.add binary decoding failed"
    let term ← Lean.ofExcept <| Lean.Parser.runParserCategory (← getEnv) `term
      ((repr decoded).pretty 1000000)
    let witness ← Elab.Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    (← Elab.Tactic.getMainGoal).assign (← instantiateMVars witness)

-- The generic opcode matcher is wide. Use its small kernel equations on
-- the opcode subset exercised by the resident Nat.add binary.
open private decodeInstr_unreachable decodeInstr_ret decodeInstr_i32
  from FirBlueprint.Targets.BinaryRoundTrip
open private readMemArg from FirBlueprint.Targets.WasmBinaryDecoder

attribute [local cbv_opaque] decodeInstr
attribute [local cbv_eval] decodeInstr_unreachable decodeInstr_ret decodeInstr_i32

@[local cbv_eval] private theorem decodeInstr_eqz (input : List UInt8) :
    decodeInstr 0x45 input = .ok (.eqz, input) := rfl

@[local cbv_eval] private theorem decodeInstr_eq (input : List UInt8) :
    decodeInstr 0x46 input = .ok (.eq, input) := rfl

@[local cbv_eval] private theorem decodeInstr_ne (input : List UInt8) :
    decodeInstr 0x47 input = .ok (.ne, input) := rfl

@[local cbv_eval] private theorem decodeInstr_ltU (input : List UInt8) :
    decodeInstr 0x49 input = .ok (.ltU, input) := rfl

@[local cbv_eval] private theorem decodeInstr_add (input : List UInt8) :
    decodeInstr 0x6a input = .ok (.add, input) := rfl

@[local cbv_eval] private theorem decodeInstr_sub (input : List UInt8) :
    decodeInstr 0x6b input = .ok (.sub, input) := rfl

@[local cbv_eval] private theorem decodeInstr_mul (input : List UInt8) :
    decodeInstr 0x6c input = .ok (.mul, input) := rfl

@[local cbv_eval] private theorem decodeInstr_and (input : List UInt8) :
    decodeInstr 0x71 input = .ok (.and, input) := rfl

@[local cbv_eval] private theorem decodeInstr_shrU (input : List UInt8) :
    decodeInstr 0x76 input = .ok (.shrU, input) := rfl

@[local cbv_eval] private theorem decodeInstr_orI64 (input : List UInt8) :
    decodeInstr 0x84 input = .ok (.orI64, input) := rfl

@[local cbv_eval] private theorem decodeInstr_shlI64 (input : List UInt8) :
    decodeInstr 0x86 input = .ok (.shlI64, input) := rfl

@[local cbv_eval] private theorem decodeInstr_wrapI64 (input : List UInt8) :
    decodeInstr 0xa7 input = .ok (.wrapI64, input) := rfl

@[local cbv_eval] private theorem decodeInstr_extendUI32 (input : List UInt8) :
    decodeInstr 0xad input = .ok (.extendUI32, input) := rfl

@[local cbv_eval] private theorem decodeInstr_br (input : List UInt8) :
    decodeInstr 0x0c input = (Wasm.Instruction.br <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_call (input : List UInt8) :
    decodeInstr 0x10 input = (Wasm.Instruction.call <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_localGet (input : List UInt8) :
    decodeInstr 0x20 input = (Wasm.Instruction.localGet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_localSet (input : List UInt8) :
    decodeInstr 0x21 input = (Wasm.Instruction.localSet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_globalGet (input : List UInt8) :
    decodeInstr 0x23 input = (Wasm.Instruction.globalGet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_globalSet (input : List UInt8) :
    decodeInstr 0x24 input = (Wasm.Instruction.globalSet <$> decodeU32 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_load32 (input : List UInt8) :
    decodeInstr 0x28 input = (Wasm.Instruction.load32 <$> readMemArg : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_store32 (input : List UInt8) :
    decodeInstr 0x36 input = (Wasm.Instruction.store32 <$> readMemArg : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_constI64 (input : List UInt8) :
    decodeInstr 0x42 input = (Wasm.Instruction.constI64 <$> decodeS64 : WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_memorySize (input : List UInt8) :
    decodeInstr 0x3f input = ((do expectByte 0; pure Wasm.Instruction.memorySize) :
      WasmBinaryDecoder.Parser _) input := rfl

@[local cbv_eval] private theorem decodeInstr_memoryGrow (input : List UInt8) :
    decodeInstr 0x40 input = ((do expectByte 0; pure Wasm.Instruction.memoryGrow) :
      WasmBinaryDecoder.Parser _) input := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 10000000 in
private theorem natAdd_decode : decodeWasmModule natAddBytes = .ok natAddDecoded := by
  cbv

private def natAddColdBranch : Wasm.Program := [.localGet 3, .localGet 4, .call 22, .localSet 6]

private def natAddEntryPrefix : Wasm.Program :=
  (natAddResidentEntry natAddColdBranch natAddColdBranch).body.dropLast

set_option maxRecDepth 8192 in
private theorem natAdd_decodedEntry :
    natAddDecoded.funcs[0]? = some
      { natAddResidentEntry natAddColdBranch natAddColdBranch with
        typeIdx := some 0
        body := natAddEntryPrefix ++ [.ret, .unreachable] } := by
  cbv

private theorem natAddBytes_wp
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {store : Wasm.Store α} {entry : Nat} {suffix : Wasm.Program} {typeIdx : Option Nat}
    (noImport : m.imports[entry]? = none)
    (found : m.funcs[entry - m.imports.length]? = some
      { natAddResidentEntry natAddColdBranch natAddColdBranch with
        typeIdx, body := natAddEntryPrefix ++ .ret :: suffix })
    (left right : Nat) (sumFits : left + right ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m entry store
      [natAddImmediateWord right (by omega), natAddImmediateWord left (by omega)]
      (fun final values => final = store ∧
        values = [natAddImmediateWord (left + right) sumFits]) := by
  have leftFits : left ≤ maxImmediatePayload := by omega
  have rightFits : right ≤ maxImmediatePayload := by omega
  have leftTag : 1 &&& UInt32.ofNat (Word32.encodeImmediate left leftFits).value = 1 := by
    rw [UInt32.and_comm, Word32.encodeImmediate_and_one]
  have rightTag : 1 &&& UInt32.ofNat (Word32.encodeImmediate right rightFits).value = 1 := by
    rw [UInt32.and_comm, Word32.encodeImmediate_and_one]
  have leftDecode := Word32.encodeImmediate_shr_one left leftFits
  have rightDecode := Word32.encodeImmediate_shr_one right rightFits
  have sumLt : UInt32.ofNat (left + right) < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt']
    · change left + right < 2147483648
      unfold maxImmediatePayload at sumFits
      omega
    · change left + right < 4294967296
      unfold maxImmediatePayload at sumFits
      omega
  apply terminatesWith_of_wp_return_suffix
    (f := { natAddResidentEntry natAddColdBranch natAddColdBranch with typeIdx })
    (beforeReturn := natAddEntryPrefix) noImport found
  simp only [natAddEntryPrefix, natAddColdBranch, natAddResidentEntry, List.dropLast,
    Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.map_cons, List.map_nil, natAddImmediateWord,
    FirTalos.Concrete.ResidentPrimitives.immediateNaturalPairTest,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_const_cons,
    Wasm.wp_and_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceLT, ↓reduceIte, leftTag, rightTag]
  apply Wasm.wp_iff_cons (c := 1) rfl
  rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  simp only [FirTalos.Concrete.ResidentPrimitives.immediateNaturalPayload,
    List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.wp_const_cons,
    Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl,
    Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.wp_ltU_cons, Wasm.Locals.get,
    Wasm.Locals.set?, List.length_cons, List.length_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceLT, ↓reduceIte, leftDecode, rightDecode,
    FirTalos.Concrete.ResidentNat.uint32_ofNat_add_comm left right, ite_eq_left sumLt]
  apply Wasm.wp_iff_cons (c := 1) rfl
  rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  simp [Wasm.Function.numParams, FunctionBodyPost]
  simpa using inlineBoxImmediate (left + right) sumFits

attribute [local cbv_eval] toString_eval

private theorem natAdd_decodedImports : natAddDecoded.imports = [] := by cbv

private theorem natAdd_decodedExport :
    natAddDecoded.findExport natAddDeclaration.name.toString = some 0 := by cbv

set_option maxRecDepth 8192 in
private theorem natAdd_byteSize : natAddBytes.size = 3722 := by cbv

set_option maxRecDepth 8192 in
private theorem natAdd_artifactHeader :
    natAddBytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] := by
  cbv

/-- The captured resident Nat.add binary preserves immediate addition after decoding. -/
theorem natAddDecodedArtifactPreservation :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      bytes = natAddBytes ∧
      bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
      decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧
      decoded.findExport natAddDeclaration.name.toString = some entry ∧
      ∀ (runtime : RuntimeState) (left right : Nat) (sumFits : left + right ≤ 2147483647)
        (observation : Observation) (value : Value),
        ExecEvaluates validationExternals
          (initialState natAddProgram natAddDeclaration.name
            #[natAddTaggedValue left, natAddTaggedValue right] runtime) observation →
        observation.outcome = .returned value →
        value = natAddTaggedValue (left + right) ∧ observation.heap = runtime.heap ∧
        Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
          (FirTalos.Concrete.initialStore linked decoded)
          [natAddImmediateWord right (by change right ≤ 2147483647; omega),
            natAddImmediateWord left (by change left ≤ 2147483647; omega)]
          (fun final values =>
            final = FirTalos.Concrete.initialStore linked decoded ∧
            values = [natAddImmediateWord (left + right) sumFits]) := by
  obtain ⟨kind, compatible, lowered, valid⟩ := validated_symbolicNatAdd
  refine ⟨_, _, natAddBytes, natAddDecoded, 0, lowered, linkedByProduction kind compatible valid,
    rfl, natAdd_artifactHeader, natAdd_decode, natAdd_decodedImports,
    natAdd_decodedExport, ?_⟩
  intro runtime left right sumFits observation value evaluated returned
  obtain ⟨expected, ⟨_, final, run, done⟩, outcome, heap⟩ :=
    natAddResidentSourceObservation runtime left right sumFits
  obtain ⟨_, final', run', done'⟩ := evaluated
  have finalEq : final = final' := ExecSteps.final_eq_of_done run done run' done'
  have observationEq : expected = observation :=
    ExecResult.done.inj (done.symm.trans (finalEq ▸ done'))
  subst observation
  refine ⟨Outcome.returned.inj (returned.symm.trans outcome), heap, ?_⟩
  exact natAddBytes_wp (by simp [natAdd_decodedImports])
    (by simpa only [natAdd_decodedImports, List.length_nil, Nat.sub_zero] using natAdd_decodedEntry)
    left right sumFits

/-- The captured 3,722-byte module returns the tagged representation of 42 for 20 and 22. -/
theorem natAddDecodedArtifact_20_22 :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      bytes = natAddBytes ∧ bytes.size = 3722 ∧
      decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
      decoded.findExport natAddDeclaration.name.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
        (FirTalos.Concrete.initialStore linked decoded) [.i32 45, .i32 41]
        (fun final values =>
          final = FirTalos.Concrete.initialStore linked decoded ∧ values = [.i32 85]) := by
  obtain ⟨symbolic, linked, bytes, decoded, entry, lowered, linkedOk, sameBytes, _, decodedOk,
    imports, exported, preserved⟩ := natAddDecodedArtifactPreservation
  subst bytes
  obtain ⟨_, evaluated, returned, _⟩ := natAddResidentSourceObservation {} 20 22 (by decide)
  exact ⟨symbolic, linked, natAddBytes, decoded, entry, lowered, linkedOk, rfl,
    natAdd_byteSize, decodedOk, imports, exported,
    (preserved {} 20 22 (by decide) _ _ evaluated returned).2.2⟩

end FirBlueprint.Targets.BinaryRoundTrip
