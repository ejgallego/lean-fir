import FirBlueprint.Targets.WasmDecoderEquations
import FirBlueprint.Targets.NameSpelling
import FirBlueprint.Targets.ClosedBinary
import FirBlueprint.Targets.NatAddResidentLinkedUnconditional

set_option autoImplicit false

namespace FirBlueprint.Targets.BinaryRoundTrip

open WasmBinaryDecoder

open Lean Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Correctness
open FirTalos.Concrete (Host)
open private validationExternals from Fir.Validation.LCNF
open FirBlueprint.Targets.NameSpelling
open private linkedCandidate linkedByProduction validated_symbolicNatAdd from
  FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private natAddImmediateBody from FirBlueprint.Targets.NatAddResidentLinked

-- Executable coverage of the production bytes, independent of the kernel proofs.
open Fir.Wasm.Emit in
@[noinline] private def encodeAndDecode (linked : Fir.Wasm.Module) : Except String (Nat × Wasm.Module) := do
  let bytes ← (encodeValidated linked).mapError fun _ => "Nat.add binary encoding failed"
  unless bytes.extract 0 8 == ByteArray.mk header do
    throw "Nat.add binary header mismatch"
  return (bytes.size, ← decodeWasmModule bytes)

open Lean in
@[noinline] private def checkDecodedNatAdd (linked : Fir.Wasm.Module) (decoded : Wasm.Module) :
    Except String Unit := do
  decoded.validate
  unless decoded.imports.isEmpty do
    throw "decoded Nat.add unexpectedly imports functions"
  let some entry := decoded.findExport (``sourceNatAdd).toString
    | throw "decoded Nat.add export missing"
  let store := FirTalos.Concrete.initialStore linked decoded
  match Wasm.run 64 decoded entry store [.i32 45, .i32 41] Wasm.HostEnv.empty with
  | .Success values _ =>
    unless values == [.i32 85] do throw "decoded Nat.add did not return i32 85"
  | _ => throw "decoded Nat.add did not terminate successfully"

open Lean Lean.Elab.Command Fir.Wasm Fir.Wasm.Emit in
run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``natAddProgram
  let .ok symbolic := lowerSupported program | throwError "Nat.add lowering failed"
  let .ok linked := ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic
    | throwError "Nat.add resident linking failed"
  let (size, decoded) ← ofExcept (encodeAndDecode linked)
  ofExcept (checkDecodedNatAdd linked decoded)
  logInfo m!"Decoded resident Nat.add: {size} bytes, version-1 header, zero imports, 20 + 22 returns i32 85"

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
open FirBlueprint.Targets.WasmDecoderEquations
open private decodeInstr_unreachable decodeInstr_ret decodeInstr_i32
  from FirBlueprint.Targets.BinaryRoundTrip
open FirBlueprint.Targets.BinaryRoundTrip.ClosedBinary

attribute [local cbv_opaque] decodeInstr
attribute [local cbv_eval] decodeInstr_unreachable decodeInstr_ret decodeInstr_i32

attribute [local cbv_eval] decodeInstr_eqz decodeInstr_eq decodeInstr_ne decodeInstr_ltU
  decodeInstr_add decodeInstr_sub decodeInstr_mul decodeInstr_and decodeInstr_shrU
  decodeInstr_orI64 decodeInstr_shlI64 decodeInstr_wrapI64 decodeInstr_extendUI32 decodeInstr_br
  decodeInstr_call decodeInstr_localGet decodeInstr_localSet decodeInstr_globalGet
  decodeInstr_globalSet decodeInstr_load32 decodeInstr_store32 decodeInstr_constI64
  decodeInstr_memorySize decodeInstr_memoryGrow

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
  apply terminatesWith_of_wp_return_suffix
    (f := { natAddResidentEntry natAddColdBranch natAddColdBranch with typeIdx })
    (beforeReturn := natAddEntryPrefix) noImport found
  exact natAddImmediateBody natAddColdBranch natAddColdBranch typeIdx left right sumFits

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

section ProductionIndices

open private Fir.Wasm.Emit.Context from Fir.Wasm.Emit.Binary

open private EncodeIndex EncodeIndex.callTargets EncodeIndex.functionTargets Context Context.module
  Context.function Context.labels Context.index Context.localIndices buildLocalIndex buildEncodeIndex insertCallTarget
  findLabelIndex? from Fir.Wasm.Emit.Binary
open private functionEncodeContext IndexAgreement IndexAgreement.mk InstructionsFit InstructionFits
  FitsIndex pushLabel findLabelIndex_eq signatures globalRows memoryExportName encoderFunctionFlow
  from FirBlueprint.Targets.BinaryRoundTrip

open private linkedEntry retainedHelpers linkedAdapted linkedValid observedWasm
  entryInstructions from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

attribute [local cbv_eval] spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt spellingNatdecLe

private theorem linkedView (kind : AbiKind) :
    linkedCandidate kind = {
      imports := #[]
      functions := #[linkedEntry kind] ++ retainedHelpers
      exports := #[``sourceNatAdd] ++ ResidentLinker.allocatorExports
      initializers := #[]
      runtimeOperations := #[]
      memory := some ResidentRuntime.residentMemory
      globals := #[{ kind := .uint32, init := .i32 (UInt32.ofNat heapBase) }] } := rfl

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option cbv.maxSteps 2000000

private theorem linkedDistinct (kind : AbiKind) :
    ((linkedCandidate kind).functions.toList.map Fir.Wasm.Function.name).Nodup := by
  apply of_decide_eq_true
  rw [linkedView]
  cbv

private theorem linkedExportsFound (kind : AbiKind) :
    ∀ n ∈ (linkedCandidate kind).exports.toList,
      ((linkedCandidate kind).functions.findIdx? (·.name == n)).isSome := by
  apply List.all_eq_true.mp
  rw [linkedView]
  cbv

private theorem linkedIndices (kind : AbiKind) : ModuleIndexAgreement (linkedCandidate kind) := by
  obtain ⟨calls, names⟩ := closedLookups (linkedCandidate kind) rfl (linkedDistinct kind)
  constructor
  · intro fn _
    exact IndexAgreement.mk (localLookup fn) calls
  · intro n hn
    obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (linkedExportsFound kind n hn)
    exact ⟨i, found, (names n).trans (by simpa only [show (linkedCandidate kind).imports.size = 0 from rfl, Nat.zero_add] using found)⟩

attribute [local cbv_eval] instructionByteBound.eq_def instructionsByteBound.eq_def

private theorem linkedLimits (kind : AbiKind) : ModuleByteBounds (linkedCandidate kind) := by
  rw [linkedView]
  -- Check each section's arithmetic independently so the kernel can share the proofs.
  constructor <;> as_aux_lemma => cbv

attribute [local cbv_eval] controlFits.eq_def controlsFit.eq_def

private theorem linkedBodiesSmall (kind : AbiKind) :
    (linkedCandidate kind).functions.toList.all (fun fn =>
      decide (fn.params.size + fn.locals.size < 2 ^ 32) && controlsFit 0 fn.body) := by
  rw [linkedView]
  cbv

private theorem linkedFit (kind : AbiKind) :
    ∀ fn ∈ (linkedCandidate kind).functions.toList,
      InstructionsFit (functionEncodeContext (linkedCandidate kind) (buildEncodeIndex (linkedCandidate kind)) fn)
        fn.body := by
  intro fn h
  have ⟨loc, safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (linkedBodiesSmall kind) fn h)
  have noImports : (linkedCandidate kind).imports = #[] := by rw [linkedView]
  have count : (linkedCandidate kind).functions.size < 2 ^ 32 := by
    rw [linkedView]
    simp [retainedHelpers]
  exact closedFit (linkedCandidate kind) fn noImports (of_decide_eq_true loc) count
    (closedLookups (linkedCandidate kind) noImports (linkedDistinct kind)).1 safe

private theorem linkedDecoded (kind : AbiKind) (h : AbiKind.tobject.leanCompatible kind = true) :
    ∃ bytes decoded suffix,
      Fir.Wasm.Emit.encodeValidated (linkedCandidate kind) = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧ decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧ decoded.findExport natAddDeclaration.name.toString = some 0 ∧
      decoded.funcs[0]? = some {natAddResidentEntry natAddColdBranch natAddColdBranch with
        typeIdx := some 0, body := natAddEntryPrefix ++ .ret :: suffix} := by
  obtain ⟨adapted, adapt, layout⟩ := linkedAdapted kind h
  obtain ⟨bytes, decoded, encoded, header, dec, imports, exports, _, row⟩ :=
    decodeModule_encodeValidated _ _ (linkedValid kind h) adapt (linkedIndices kind) (linkedFit kind)
      (linkedLimits kind) (.inl (by rw [linkedView]))
  rw [layout] at imports exports row
  have entry : observedWasm.funcs[0]? = some (natAddResidentEntry natAddColdBranch natAddColdBranch) := by cbv
  obtain ⟨fn, prog, flow, hf, hp, _, _, phys⟩ := row 0 _ entry
  have first : (linkedCandidate kind).functions[0]? = some (linkedEntry kind) := by
    rw [linkedView]
    apply Array.getElem?_append_left (by change 0 < 1; decide)
  have eqFn := Option.some.inj (hf.symm.trans first)
  subst fn
  have eqProg : prog = (natAddResidentEntry natAddColdBranch natAddColdBranch).body :=
    Except.ok.inj (hp.symm.trans (entryInstructions kind))
  subst prog
  let suffix : Wasm.Program := if flow.fallthrough.isNone then [.unreachable] else []
  have idx : (linkedCandidate kind).imports.size + 0 = 0 := by rw [linkedView]; rfl
  rw [idx] at phys
  refine ⟨bytes, decoded, suffix, encoded, header, dec, imports.trans (by rfl), ?_, ?_⟩
  · unfold Wasm.Module.findExport
    rw [exports]
    cbv
  · exact phys

end ProductionIndices

/-- Production lowering, linking, encoding and decoding preserve immediate Nat.add. -/
theorem natAddWasmBytesPreservation_unconditional :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      Fir.Wasm.Emit.encodeValidated linked = .ok bytes ∧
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
  obtain ⟨bytes, decoded, suffix, encoded, header, dec, imports, exported, found⟩ :=
    linkedDecoded kind compatible
  refine ⟨_, _, bytes, decoded, 0, lowered, linkedByProduction kind compatible valid,
    encoded, header, dec, imports, exported, ?_⟩
  intro runtime left right sumFits observation value evaluated returned
  obtain ⟨expected, ⟨_, final, run, done⟩, outcome, heap⟩ :=
    natAddResidentSourceObservation runtime left right sumFits
  obtain ⟨_, final', run', done'⟩ := evaluated
  have finalEq : final = final' := ExecSteps.final_eq_of_done run done run' done'
  have observationEq : expected = observation :=
    ExecResult.done.inj (done.symm.trans (finalEq ▸ done'))
  subst observation
  refine ⟨Outcome.returned.inj (returned.symm.trans outcome), heap, ?_⟩
  exact natAddBytes_wp (by simp [imports])
    (by simpa only [imports, List.length_nil, Nat.sub_zero] using found)
    left right sumFits

/-- The linked production module returns the tagged representation of 42 for 20 and 22. -/
theorem natAddWasmBytes_20_22_unconditional :
    ∃ (symbolic linked : Fir.Wasm.Module) (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat),
      lowerSupported natAddProgram = .ok symbolic ∧
      ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked ∧
      Fir.Wasm.Emit.encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧
      decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
      decoded.findExport natAddDeclaration.name.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
        (FirTalos.Concrete.initialStore linked decoded) [.i32 45, .i32 41]
        (fun final values =>
          final = FirTalos.Concrete.initialStore linked decoded ∧ values = [.i32 85]) := by
  obtain ⟨symbolic, linked, bytes, decoded, entry, lowered, linkedOk, encoded, header, decodedOk,
    imports, exported, preserved⟩ := natAddWasmBytesPreservation_unconditional
  obtain ⟨_, evaluated, returned, _⟩ := natAddResidentSourceObservation {} 20 22 (by decide)
  exact ⟨symbolic, linked, bytes, decoded, entry, lowered, linkedOk, encoded,
    header, decodedOk, imports, exported,
    (preserved {} 20 22 (by decide) _ _ evaluated returned).2.2⟩

end FirBlueprint.Targets.BinaryRoundTrip
