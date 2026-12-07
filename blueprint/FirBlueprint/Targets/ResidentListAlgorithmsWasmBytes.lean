import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesModule
import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesExecution

/-! The captured Lean list algorithms execute on decoded production wasm32
binaries, with linear-memory constructor cells and an empty host environment. -/

namespace FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

open Lean Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness BinaryRoundTrip ResidentBignumNatAddWasmBytes
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.CapturedRealAlgorithms

open private toString_eval from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private IndexAgreement IndexAgreement.mk checkedFunctions functionRows cost_le_sum
  emitted_moduleChoices moduleChain assembleModule binarySections encodeValidated_sections
  encoderFunctionFlow decodeModule_encodeValidated_layout from FirBlueprint.Targets.BinaryRoundTrip
open private localLookup closedLookups closedFit controlFits controlsFit from
  FirBlueprint.Targets.BinaryRoundTripUnconditional
open private assemble Sections Sections.imports Sections.memories from FirBlueprint.Targets.WasmBinaryDecoder

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] toString_eval controlFits.eq_def controlsFit.eq_def
  instructionByteBound.eq_def instructionsByteBound.eq_def
  Std.HashMap.get?_insert Std.HashMap.get?_emptyWithCapacity
  Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity
  Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity
  Std.HashMap.getElem?_insertIfNew Std.HashMap.contains_insertIfNew
  Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity

set_option maxRecDepth 8192
set_option pp.maxSteps 180
set_option maxHeartbeats 1500000
set_option cbv.maxSteps 2600000

private theorem Algorithm.closed (a : Algorithm) : a.linked.imports = #[] := by cases a <;> rfl

private theorem Algorithm.distinct (a : Algorithm) :
    (a.linked.functions.toList.map Function.name).Nodup := by
  cases a <;> apply of_decide_eq_true <;> cbv

private theorem Algorithm.indices (a : Algorithm) : ModuleIndexAgreement a.linked := by
  obtain ⟨calls, names⟩ := closedLookups a.linked a.closed a.distinct
  constructor
  · intro fn _
    exact IndexAgreement.mk (localLookup fn) calls
  · intro n hn
    have allExports : a.linked.exports.toList.all
        (fun n => (a.linked.functions.findIdx? (·.name == n)).isSome) = true := by cases a <;> cbv
    obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allExports n hn)
    exact ⟨i, found, (names n).trans (by simpa only [a.closed, Array.size_empty, Nat.zero_add] using found)⟩

private theorem Algorithm.fits (a : Algorithm) : ModuleInstructionsFit a.linked := by
  intro fn h
  have small : a.linked.functions.toList.all (fun fn =>
      decide (fn.params.size + fn.locals.size < 2 ^ 32) && controlsFit 0 fn.body) = true := by
    cases a <;> cbv
  have ⟨loc, safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp small fn h)
  exact closedFit a.linked fn a.closed (of_decide_eq_true loc)
    (by cases a <;> decide) (closedLookups a.linked a.closed a.distinct).1 safe

private theorem Algorithm.bounds (a : Algorithm) : ModuleByteBounds a.linked := by
  cases a <;> constructor <;> as_aux_lemma => cbv

private theorem Algorithm.dataEmpty (a : Algorithm) : a.linked.dataSegments = #[] := by cases a <;> rfl

private theorem assembleExtra {s : Sections} {decoded : Wasm.Module}
    (imports : Sections.imports s = []) (memory : (Sections.memories s).length ≤ 1)
    (assembled : assemble s = .ok decoded) : decoded.extraMemories = [] := by
  simp only [assemble, imports, List.filterMap_nil, List.unzip_nil, List.nil_append,
    Bind.bind, Except.bind, pure, Except.pure] at assembled
  split at assembled <;> try contradiction
  split at assembled <;> try contradiction
  split at assembled <;> try contradiction
  cases assembled
  simpa using List.drop_eq_nil_of_le memory

private theorem Algorithm.decodedExtra (a : Algorithm) {bytes : ByteArray} {decoded : Wasm.Module}
    (encoded : encodeValidated a.linked = .ok bytes)
    (decodedOk : WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded) :
    decoded.extraMemories = [] := by
  let m := a.linked
  obtain ⟨gs, mapped, _⟩ := FirTalos.Correctness.adapt_preserves_module_layout a.adapted
  obtain ⟨rs, fs, _, code, rows⟩ := functionRows m _ gs mapped
    (checkedFunctions m a.valid) a.indices.functions a.fits
    (fun f hf => Nat.lt_of_le_of_lt (by have := cost_le_sum functionByteBound hf; omega) a.bounds.code)
  have fields := emitted_moduleChoices m rs a.indices fs code
  have chain := moduleChain m rs a.indices a.bounds fs
    (fun r hr => ⟨(rows r hr).1, (rows r hr).2.1⟩)
  obtain ⟨expected, assembled, _, _, _, _⟩ := assembleModule m rs fs (Or.inl a.dataEmpty)
  have enc := (encodeValidated_sections m).trans (congrArg (Except.map _) fields)
  have dec := decodeModule_production _ _ _ _ _ enc fields chain assembled
  rw [Except.ok.inj (enc.symm.trans encoded), decodedOk] at dec
  have same := Except.ok.inj dec
  subst expected
  apply assembleExtra _ _ assembled
  · simp [binarySections, m, a.closed]
  · change (m.memory.toList.map _).length ≤ 1
    cases a <;> decide

private def terminalFits (terminal : Wasm.Program) (dead : Bool) (prog : Wasm.Program) : Bool :=
  match terminal, dead with
  | [], true =>
    match prog.getLast? with
    | some .ret | some .unreachable => true
    | _ => false
  | [], false | [.unreachable], true => true
  | _, _ => false

private theorem terminalFits_agrees {terminal prog : Wasm.Program} {dead : Bool}
    (ok : terminalFits terminal dead prog = true) :
    prog ++ terminal = prog ++ (if dead then [.unreachable] else []) ∨
      ∃ pre ending, (ending = Wasm.Instruction.ret ∨ ending = .unreachable) ∧
        prog ++ terminal = pre ++ [ending] ∧
        prog ++ (if dead then [.unreachable] else []) = pre ++ [ending, .unreachable] := by
  unfold terminalFits at ok
  split at ok
  · simp only [List.append_nil, ↓reduceIte]
    split at ok
    · rename_i last
      obtain ⟨pre, eq⟩ := List.getLast?_eq_some_iff.mp last
      exact .inr ⟨pre, .ret, .inl rfl, eq, by rw [eq, List.append_assoc]; rfl⟩
    · rename_i last
      obtain ⟨pre, eq⟩ := List.getLast?_eq_some_iff.mp last
      exact .inr ⟨pre, .unreachable, .inr rfl, eq, by rw [eq, List.append_assoc]; rfl⟩
    · contradiction
  · exact .inl rfl
  · exact .inl rfl
  · contradiction

private def functionTerminalFits (m : Fir.Wasm.Module) (f : Fir.Wasm.Function) : Bool :=
  match FirTalos.instructions m f [] f.body, encoderFunctionFlow m m.checkIndex f with
  | .ok prog, .ok flow => terminalFits (FirTalos.functionTerminal m f) flow.fallthrough.isNone prog
  | _, _ => false

private theorem Algorithm.rowFits (a : Algorithm) :
    a.linked.functions.toList.all (functionTerminalFits a.linked) = true := by
  cases a <;> cbv

/-- Exact bytes and decoder observations for one production list program. -/
structure ProductionBinary (a : Algorithm) (bytes : ByteArray) (decoded : Wasm.Module) : Prop where
  encoded : encodeValidated a.linked = .ok bytes
  header : bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
  decodedOk : WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded
  closed : decoded.imports = []
  memory : decoded.memory = a.target.wasmModule.memory
  exported : decoded.findExport a.entry.toString = some 0
  agreement : CoreModuleAgreement a.physical decoded

private theorem Algorithm.binary (a : Algorithm) : ∃ bytes decoded, ProductionBinary a bytes decoded := by
  obtain ⟨bytes, decoded, encoded, header, dec, memory, imports, exports, length, rows⟩ :=
    decodeModule_encodeValidated_layout a.linked a.target a.valid a.adapted a.indices a.fits
      a.bounds (Or.inl a.dataEmpty)
  have physClosed : a.physical.imports = [] := by cases a <;> rfl
  have physExtra : a.physical.extraMemories = [] := by cases a <;> rfl
  refine ⟨bytes, decoded, encoded, header, dec, imports.trans physClosed, memory, ?_, ?_⟩
  · unfold Wasm.Module.findExport
    rw [exports]
    cases a <;> cbv
  · refine ⟨imports.symm, memory.symm, physExtra.trans (a.decodedExtra encoded dec).symm,
      length.symm, ?_⟩
    intro i g found
    obtain ⟨fn, prog, flow, symbol, instr, flowOk, body, decodedRow⟩ := rows i g found
    have core : a.physical.funcs.all (fun f => coreProgram f.body) = true := by cases a <;> cbv
    have member : fn ∈ a.linked.functions.toList := List.mem_of_getElem? (by simpa using symbol)
    have padding := List.all_eq_true.mp a.rowFits fn member
    change functionTerminalFits a.linked fn = true at padding
    simp only [functionTerminalFits, instr, flowOk] at padding
    refine ⟨List.all_eq_true.mp core g (List.mem_of_getElem? found), _, decodedRow, rfl, rfl, rfl, ?_⟩
    rw [body]
    exact terminalFits_agrees padding

private theorem Algorithm.immediateNaturalSum (a : Algorithm) : ImmediateNaturalSum a.physical := by
  intro host s left right fits
  let sumFn := a.physical.funcs[18]!
  let makeFn := a.physical.funcs[17]!
  have makeIndex : FirTalos.callIndex? a.linked (.declaration ResidentNumeric.makeNaturalName) =
      some 17 := by cases a <;> cbv
  have sumAdapter : FirTalos.function a.linked ResidentNumeric.naturalSumFunction = .ok sumFn := by
    cases a <;> cbv
  have makeAdapter : FirTalos.function a.linked ResidentNumeric.makeNaturalFunction = .ok makeFn := by
    cases a <;> cbv
  have sumFound : a.physical.funcs[18 - a.physical.imports.length]? = some sumFn := by cases a <;> rfl
  have makeFound : a.physical.funcs[17 - a.physical.imports.length]? = some makeFn := by cases a <;> rfl
  simpa only [List.append_nil, Word32.encodeImmediate, natWord] using
    (ResidentNat.terminatesWith_naturalSumImmediate_of_adapted
      (env := Wasm.HostEnv.empty) (store := s) (functionIndex := 18) (makeNaturalIndex := 17)
      (tail := []) fits sumAdapter makeIndex makeAdapter (by cases a <;> rfl) sumFound
      (by cases a <;> rfl) makeFound)

private noncomputable def Algorithm.validateNaturalHeap (a : Algorithm) : Wasm.Program :=
  match a.physical.funcs[14]!.body[3]? with
  | some (Wasm.Instruction.iff _ _ _ heap _ _) => heap
  | _ => []

private theorem Algorithm.installed (a : Algorithm) : ListInstallation a a.physical := by
  refine {
    closed := by cases a <;> rfl
    entry := by cases a <;> rfl
    nilLiteral := by cases a <;> rfl
    tailLength := by intro h; cases h; rfl
    oneLength := by intro h; cases h; rfl
    headSum := by intro h; cases h; rfl
    tailSum := by intro h; cases h; rfl
    release := by cases a <;> rfl
    validateNat := ⟨a.validateNaturalHeap, by cases a <;> rfl⟩
    low := by cases a <;> rfl
    high := by cases a <;> rfl
    add := by cases a <;> rfl
    naturalSum := a.immediateNaturalSum }

private theorem Algorithm.executeDecoded (a : Algorithm)
    {bytes : ByteArray} {decoded : Wasm.Module} (binary : ProductionBinary a bytes decoded)
    {xs : List Nat} {s : Wasm.Store Host} {word : UInt32}
    (list : ResidentImmediateNatList s.mem word xs) (fits : a.result xs ≤ maxImmediatePayload) :
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded 0 s [.i32 word]
      (fun final out => final = s ∧ out = [.i32 (natWord (a.result xs))]) :=
  terminatesWith_of_decodedCoreModule binary.agreement (a.installed.terminates list fits)

/-- The captured recursive length export compiles to a closed production
binary and returns the tagged length of every admitted list. -/
theorem capturedRecursiveLengthWasmBytes_unconditional :
    ∃ symbolic linked target bytes decoded entry,
      lowerSupported capturedRecursiveLength = .ok symbolic ∧
      ResidentLinker.linkModule lengthPolicy symbolic = .ok linked ∧
      validateModule linked = .ok () ∧ FirTalos.adapt linked = .ok target ∧
      encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
      WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
      decoded.memory = target.wasmModule.memory ∧
      decoded.findExport (``sourceRecursiveLength).toString = some entry ∧
      ∀ (xs : List Nat) (s : Wasm.Store Host) (listWord : UInt32),
        xs.length ≤ 2147483647 → ResidentImmediateNatList s.mem listWord xs →
        Wasm.TerminatesWith Wasm.HostEnv.empty decoded entry s [.i32 listWord]
          (fun final out => final = s ∧ out = [.i32 (UInt32.ofNat (xs.length * 2 + 1))]) := by
  let a := Algorithm.length
  obtain ⟨bytes, decoded, binary⟩ := a.binary
  exact ⟨_, _, _, bytes, decoded, 0, a.lowered, a.linkedByProduction, a.valid, a.adapted,
    binary.encoded, binary.header, binary.decodedOk, binary.closed, binary.memory,
    binary.exported, fun _ _ _ fits list => a.executeDecoded binary list fits⟩

/-- The captured recursive sum export compiles to a closed production binary
and returns the tagged sum of every admitted list whose sum fits. -/
theorem capturedListSumWasmBytes_unconditional :
    ∃ symbolic linked target bytes decoded entry,
      lowerSupported capturedListSum = .ok symbolic ∧
      ResidentLinker.linkModule sumPolicy symbolic = .ok linked ∧
      validateModule linked = .ok () ∧ FirTalos.adapt linked = .ok target ∧
      encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
      WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] ∧
      decoded.memory = target.wasmModule.memory ∧
      decoded.findExport (``sourceListSum).toString = some entry ∧
      ∀ (xs : List Nat) (s : Wasm.Store Host) (listWord : UInt32),
        xs.sum ≤ 2147483647 → ResidentImmediateNatList s.mem listWord xs →
        Wasm.TerminatesWith Wasm.HostEnv.empty decoded entry s [.i32 listWord]
          (fun final out => final = s ∧ out = [.i32 (UInt32.ofNat (xs.sum * 2 + 1))]) := by
  let a := Algorithm.sum
  obtain ⟨bytes, decoded, binary⟩ := a.binary
  exact ⟨_, _, _, bytes, decoded, 0, a.lowered, a.linkedByProduction, a.valid, a.adapted,
    binary.encoded, binary.header, binary.decodedOk, binary.closed, binary.memory,
    binary.exported, fun _ _ _ fits list => a.executeDecoded binary list fits⟩

section SourceExecution

open Fir.LeanIR.Impure
open FirBlueprint.Targets.CoreFragment FirBlueprint.Targets.ObjectFamilyRCFragment
open private validationExternals from Fir.Validation.LCNF
open private lengthSource sumSource TemporaryNat.argument
  from FirBlueprint.Targets.CapturedRealAlgorithms
open private codeState yieldState invokeSaturated sourceLetStep sourceCallSteps sourceAddSteps
  from FirBlueprint.Targets.CoreFragmentExecution

private theorem rcYields {program : Fir.LeanIR.ImpureProgram}
    {runtime final : RuntimeState} {env : Env} {code : Lean.Compiler.LCNF.Code .impure}
    {value : Value} {bytes : Nat}
    (execution : RCExecutionBudget program runtime env code final value bytes) :
    ∃ steps finalEnv, ExecSteps validationExternals steps (codeState program runtime env code)
      (yieldState program final finalEnv value) := by
  induction execution with
  | ret found =>
    rename_i currentEnv _ _ _
    exact ⟨1, currentEnv, .step
      (by simp [executeStep, coreStep, codeState, yieldState, lookupValue, found]) (.refl _)⟩
  | literal source _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, pure, Except.pure])) continued⟩
  | ctor source operands allocated _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, operands, allocated,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | proj source found projected _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, lookupValue, found, projected,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | caseOf selected _ ih =>
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, lookedUp, tagged, chosen]) continued⟩
  | call source operands found code nonempty bound _ _ callIH nextIH =>
    obtain ⟨_, _, calleeSteps⟩ := callIH
    obtain ⟨_, finalEnv, nextSteps⟩ := nextIH
    obtain ⟨steps, executed⟩ := sourceCallSteps source operands found code nonempty bound calleeSteps nextSteps
    exact ⟨steps, finalEnv, executed⟩
  | add source operands found external bound leftArg rightArg _ ih =>
    obtain ⟨_, finalEnv, continued⟩ := ih
    obtain ⟨steps, executed⟩ := sourceAddSteps source operands found external bound leftArg rightArg continued
    exact ⟨steps, finalEnv, executed⟩
  | inc found updated _ _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, lookupValue, found, updated]) continued⟩
  | dec found updated _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, lookupValue, found, updated]) continued⟩

private theorem rcEvaluates {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {args : Array Value} {decl : Lean.Compiler.LCNF.Decl .impure}
    {runtime final : RuntimeState} {env : Env} {code : Lean.Compiler.LCNF.Code .impure}
    {value : Value} {bytes : Nat}
    (found : program.findDecl? entry = some decl) (body : decl.value = .code code)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (execution : RCExecutionBudget program runtime env code final value bytes) :
    ExecEvaluates validationExternals (initialState program entry args runtime)
      (ReturnedObservation final value) := by
  obtain ⟨steps, finalEnv, ran⟩ := rcYields execution
  exact ⟨steps + 1, yieldState program final finalEnv value, .step (by
    rw [executeStep, invokeSaturated (state := initialState program entry args runtime)
      rfl found positive bound, body]
    rfl) ran, rfl⟩

/-- The captured source interpreter returns the same mathematical natural used
by the decoded Wasm theorem, on the source heap representation of the list. -/
theorem Algorithm.sourceEvaluates (a : Algorithm) {runtime : RuntimeState} {input : Value}
    {xs : List Nat} (list : EncodedNatList runtime input xs)
    (fresh : ∀ location cell, findCell? runtime.heap location = some cell →
      location < runtime.nextLocation) :
    ∃ final value, NatArgument final value (a.result xs) ∧
      ExecEvaluates validationExternals (initialState a.source a.entry #[input] runtime)
        (ReturnedObservation final value) := by
  cases a
  · obtain ⟨final, value, _, _, natural, ran⟩ := lengthSource list fresh
    exact ⟨final, value, TemporaryNat.argument natural,
      rcEvaluates recursiveLengthDecl.findDecl rfl (by decide) rfl ran⟩
  · obtain ⟨final, value, _, _, natural, ran⟩ := sumSource list fresh
    exact ⟨final, value, TemporaryNat.argument natural,
      rcEvaluates sumDecl.findDecl rfl (by decide) rfl ran⟩

end SourceExecution

private noncomputable def Algorithm.decOnceBody (a : Algorithm) : Wasm.Program :=
  a.physical.funcs[11]!.body

private noncomputable def Algorithm.decOnceHeap (a : Algorithm) : Wasm.Program :=
  match a.decOnceBody[3]? with
  | some (Wasm.Instruction.iff _ _ _ heap _ _) => heap
  | _ => []

/-- The closed binary also contains the checked decrement helper. Its tagged
arm returns unchanged when called with the checked flag. -/
theorem ProductionBinary.checkedDecOnce {a : Algorithm} {bytes : ByteArray} {decoded : Wasm.Module}
    (binary : ProductionBinary a bytes decoded) (s : Wasm.Store Host) (n : Nat)
    (fits : n ≤ maxImmediatePayload) :
    Wasm.TerminatesWith Wasm.HostEnv.empty decoded 11 s [.i32 1, .i32 (natWord n)]
      (fun final out => final = s ∧ out = []) := by
  apply terminatesWith_of_decodedCoreModule binary.agreement
  apply checkedDecOnceRun a.installed.closed
    (heap := a.decOnceHeap) (rest := a.decOnceBody.drop 4) _ n fits
  cases a <;> rfl

/-- A store with a list laid out at the initial heap frontier. -/
noncomputable def seededStore (a : Algorithm) (xs : List Nat) : Wasm.Store Host :=
  let initial := FirTalos.Concrete.initialStore a.linked a.physical
  ResidentAllocator.setFrontierStore { initial with mem := (seedNatList xs).1 } 0
    (UInt32.ofNat (heapBase + 48 * xs.length))

theorem capturedRecursiveLength_7_5_wasmBytes :
    ∃ bytes decoded, ProductionBinary .length bytes decoded ∧
      Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 (seededStore .length [7, 5]) [.i32 1024]
        (fun final out => final = seededStore .length [7, 5] ∧ out = [.i32 5]) := by
  let a := Algorithm.length
  obtain ⟨bytes, decoded, binary⟩ := a.binary
  have list := seedNatList_represents [7, 5] (by decide)
    (by
      intro n member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> decide)
  exact ⟨bytes, decoded, binary,
    a.executeDecoded (xs := [7, 5]) (s := seededStore a [7, 5]) binary list (by decide)⟩

theorem capturedListSum_7_5_30_wasmBytes :
    ∃ bytes decoded, ProductionBinary .sum bytes decoded ∧
      Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0 (seededStore .sum [7, 5, 30]) [.i32 1024]
        (fun final out => final = seededStore .sum [7, 5, 30] ∧ out = [.i32 85]) := by
  let a := Algorithm.sum
  obtain ⟨bytes, decoded, binary⟩ := a.binary
  have list := seedNatList_represents [7, 5, 30] (by decide)
    (by
      intro n member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide)
  exact ⟨bytes, decoded, binary,
    a.executeDecoded (xs := [7, 5, 30]) (s := seededStore a [7, 5, 30]) binary list (by decide)⟩

end FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
