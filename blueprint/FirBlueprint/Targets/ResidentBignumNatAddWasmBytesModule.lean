import FirBlueprint.Targets.Common
import FirBlueprint.Targets.BinaryRoundTripUnconditional
import FirBlueprint.Targets.ResidentBignumNatAddWasmBytesTransport

set_option autoImplicit false
set_option pp.maxSteps 180

namespace FirBlueprint.Targets.ResidentBignumNatAddWasmBytes

open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Concrete.ResidentNat

open private linkedCandidate linkedByProduction validated_symbolicNatAdd linkedAdapted observedWasm
  toString_eval spellingNatadd symbolicNatAdd
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private linkedView natAddBytes natAddDecoded natAdd_decode natAdd_byteSize
  natAdd_artifactHeader natAdd_decodedImports natAdd_decodedExport natAddColdBranch
  from FirBlueprint.Targets.BinaryRoundTripUnconditional

/-- The production bytes previously captured for the immediate Nat.add proof. -/
def bytes : ByteArray := natAddBytes

/-- The decoding of the production bytes, including every resident helper. -/
def decoded : Wasm.Module := natAddDecoded

/-- The complete adapter output prior to encoding. -/
def adapted : Wasm.Module := observedWasm

/-- The cold arm shared by an overflowing immediate sum and a heap sum. -/
def coldBranch : Wasm.Program := natAddColdBranch

/-- Provenance of the single binary used by both arithmetic paths. -/
structure ProductionBinary (linked : Fir.Wasm.Module) : Prop where
  compilation : ∃ symbolic, lowerSupported natAddProgram = .ok symbolic ∧
    ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic = .ok linked
  adaptation : ∃ target, FirTalos.adapt linked = .ok target ∧ target.wasmModule = adapted
  encoding : encodeValidated linked = .ok bytes
  size : bytes.size = 3722
  header : bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
  decoding : WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded
  imports : decoded.imports = []
  exported : decoded.findExport natAddDeclaration.name.toString = some 0

private theorem agrees_of_rows {fs gs : List Wasm.Function}
    (rows : List.Forall₂ (fun f g => coreProgram f.body = true ∧ CoreFunctionAgreement f g) fs gs)
    (i : Nat) (f : Wasm.Function) (atIndex : fs[i]? = some f) :
    coreProgram f.body = true ∧ ∃ g, gs[i]? = some g ∧ CoreFunctionAgreement f g := by
  induction rows generalizing i with
  | nil => simp at atIndex
  | cons row _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst f
      exact ⟨row.1, _, rfl, row.2⟩
    | succ i => exact ih i atIndex

private theorem padded {f g : Wasm.Function} (core : coreProgram f.body = true)
    (params : g.params = f.params) (locals : g.locals = f.locals) (results : g.results = f.results)
    (body : g.body = f.body ++ [.unreachable])
    (split : f.body = f.body.dropLast ++ [.ret] ∨
      f.body = f.body.dropLast ++ [.unreachable]) :
    coreProgram f.body = true ∧ CoreFunctionAgreement f g := by
  refine ⟨core, params, locals, results, .inr ?_⟩
  rcases split with h | h
  · exact ⟨_, .ret, .inl rfl, h, by rw [body, congrArg (· ++ [.unreachable]) h, List.append_assoc]; rfl⟩
  · exact ⟨_, .unreachable, .inr rfl, h, by rw [body, congrArg (· ++ [.unreachable]) h, List.append_assoc]; rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem matchingRows :
    List.Forall₂ (fun f g => coreProgram f.body = true ∧ CoreFunctionAgreement f g)
      adapted.funcs decoded.funcs := by
  change List.Forall₂ _ observedWasm.funcs natAddDecoded.funcs
  repeat' apply List.Forall₂.cons
  all_goals first
    | exact .nil
    | exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    | exact padded rfl rfl rfl rfl rfl (.inl rfl)

theorem moduleAgreement : CoreModuleAgreement adapted decoded :=
  ⟨rfl, rfl, rfl, matchingRows.length_eq, agrees_of_rows matchingRows⟩

theorem decodedCap_eq (store : Wasm.Store Host) :
    store.memoryCap decoded 0 = store.memoryCap adapted 0 := by
  rw [Wasm.Store.memoryCap, Wasm.Store.memoryCap, Wasm.Module.memoryCap,
    Wasm.Module.memoryCap, moduleAgreement.memory, moduleAgreement.extraMemories]

theorem adaptedEntry :
    adapted.funcs[0]? = some (natAddResidentEntry coldBranch coldBranch) := by
  rfl

theorem initialAllocator (linked : Fir.Wasm.Module) :
    ResidentAllocatorRel MemoryState.initial (FirTalos.Concrete.initialStore linked decoded) 0 :=
  ResidentAllocatorRel.initial rfl rfl


section Installation

attribute [local cbv_eval] spellingNatadd toString_eval

open private checkedRow7 checkedRow8 checkedRow9
  checkedRow10 checkedRow11 checkedRow12 checkedRow13 checkedRow14 checkedRow15
  checkedRow16 checkedRow17 checkedRow18 checkedRow20
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

set_option maxRecDepth 8192 in
private def magnitudeCounts (kind : AbiKind) :
    NaturalMagnitudeCountInstallation (linkedCandidate kind) adapted where
  naturalCountTarget := adapted.funcs[9]!
  magnitudeCountTarget := adapted.funcs[16]!
  naturalCountIndex := 9
  integerCountIndex := 13
  magnitudeCountIndex := 16
  naturalCountAdapted := (checkedRow9 kind).2
  naturalCountNotImport := rfl
  naturalCountInstalled := rfl
  magnitudeCountAdapted := (checkedRow16 kind).2
  integerCountFound := by rw [linkedView]; cbv
  naturalCountFound := by rw [linkedView]; cbv
  magnitudeCountNotImport := rfl
  magnitudeCountInstalled := rfl

set_option maxRecDepth 8192 in
private def magnitudeLow (kind : AbiKind) :
    NaturalMagnitudePartInstallation (linkedCandidate kind) adapted (magnitudeCounts kind) .low where
  magnitudeTarget := adapted.funcs[17]!
  naturalLimbTarget := adapted.funcs[10]!
  magnitudeIndex := 17
  integerLimbIndex := 14
  naturalLimbIndex := 10
  magnitudeAdapted := (checkedRow17 kind).2
  magnitudeCountFound := by change _ = some 16; rw [linkedView]; cbv
  integerLimbFound := by rw [linkedView]; cbv
  naturalLimbFound := by rw [linkedView]; cbv
  magnitudeNotImport := rfl
  magnitudeInstalled := rfl
  naturalLimbAdapted := (checkedRow10 kind).2
  naturalLimbNotImport := rfl
  naturalLimbInstalled := rfl

set_option maxRecDepth 8192 in
private def magnitudeHigh (kind : AbiKind) :
    NaturalMagnitudePartInstallation (linkedCandidate kind) adapted (magnitudeCounts kind) .high where
  magnitudeTarget := adapted.funcs[18]!
  naturalLimbTarget := adapted.funcs[11]!
  magnitudeIndex := 18
  integerLimbIndex := 15
  naturalLimbIndex := 11
  magnitudeAdapted := (checkedRow18 kind).2
  magnitudeCountFound := by change _ = some 16; rw [linkedView]; cbv
  integerLimbFound := by rw [linkedView]; cbv
  naturalLimbFound := by rw [linkedView]; cbv
  magnitudeNotImport := rfl
  magnitudeInstalled := rfl
  naturalLimbAdapted := (checkedRow11 kind).2
  naturalLimbNotImport := rfl
  naturalLimbInstalled := rfl


private def magnitude (kind : AbiKind) :
    NaturalMagnitudeInstallation (linkedCandidate kind) adapted :=
  ⟨magnitudeCounts kind, magnitudeLow kind, magnitudeHigh kind⟩

set_option maxRecDepth 8192 in
private def validator (kind : AbiKind) :
    NaturalValidatorInstallation (linkedCandidate kind) adapted (magnitude kind) where
  targetFunction := adapted.funcs[12]!
  commonTarget := adapted.funcs[8]!
  index := 12
  commonIndex := 8
  adapted := (checkedRow12 kind).2
  commonFound := by rw [linkedView]; cbv
  naturalLowFound := by change _ = some 10; rw [linkedView]; cbv
  naturalHighFound := by change _ = some 11; rw [linkedView]; cbv
  notImport := rfl
  installed := rfl
  commonAdapted := (checkedRow8 kind).2
  commonNotImport := rfl
  commonInstalled := rfl

set_option maxRecDepth 8192 in
private def carry (kind : AbiKind) :
    NaturalSumCarryInstallation (linkedCandidate kind) adapted (magnitude kind) where
  targetFunction := adapted.funcs[20]!
  index := 20
  adapted := (checkedRow20 kind).2
  magnitudeLowFound := by change _ = some 17; rw [linkedView]; cbv
  magnitudeHighFound := by change _ = some 18; rw [linkedView]; cbv
  notImport := rfl
  installed := rfl

set_option maxRecDepth 8192 in
def sum (kind : AbiKind) : NaturalSumInstallation (linkedCandidate kind) adapted where
  targetFunction := adapted.funcs[7]!
  index := 7
  makeNaturalIndex := 6
  adapted := (checkedRow7 kind).2
  makeNaturalFound := by rw [linkedView]; cbv
  notImport := rfl
  installed := rfl

end Installation

section Encode

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity Std.HashMap.size
attribute [local cbv_eval] Std.HashMap.get?_insert Std.HashMap.get?_emptyWithCapacity
  Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity
  Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity
  Std.HashMap.getElem?_insertIfNew Std.HashMap.contains_insertIfNew
  Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity toString_eval spellingNatadd
  Std.HashMap.size_insert Std.HashMap.size_emptyWithCapacity

-- Array's kernel append iterates using dependent natural indices. Work on
-- its list representation when reducing an encoder that builds large payloads.
@[local cbv_eval] private theorem appendBytes (a b : Array UInt8) :
    Array.append a b = (a.toList ++ b.toList).toArray := by
  apply Array.toList_inj.mp
  exact Array.toList_append

attribute [local cbv_eval] List.toList_toArray List.size_toArray

@[local cbv_eval] private theorem externalNatAddName :
    Fir.Wasm.Emit.ResidentBigNumeric.externalName `Nat.add = `fir_big_ext_Nat_add := by cbv

attribute [local cbv_opaque] Fir.Wasm.Emit.ResidentBigNumeric.externalName

open private encodeInstructions_cons concat_cons from FirBlueprint.Targets.BinaryRoundTrip
attribute [local cbv_eval] encodeInstructions_cons concat_cons
attribute [local cbv_eval ←] Array.foldl_toList

open private encodeFunctionBody buildEncodeIndex buildLocalIndex Context Context.mk
  encodeVector encodeU32 encodeValueType encodeInstructions from Fir.Wasm.Emit.Binary
open private linkedEntry retainedHelpers from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

-- Keep the linked module opaque while evaluating individual encoder projections.
private noncomputable def image : Fir.Wasm.Module := linkedCandidate .tobject

attribute [local cbv_opaque] image

@[local cbv_eval] private theorem imageImports : image.imports = #[] := rfl
@[local cbv_eval] private theorem imageFunctions :
    image.functions = #[linkedEntry .tobject] ++ retainedHelpers := rfl
@[local cbv_eval] private theorem imageExports :
    image.exports = #[``sourceNatAdd] ++ ResidentLinker.allocatorExports := rfl
@[local cbv_eval] private theorem imageInitializers : image.initializers = #[] := rfl
@[local cbv_eval] private theorem imageOperations : image.runtimeOperations = #[] := rfl
@[local cbv_eval] private theorem imageMemory : image.memory = some ResidentRuntime.residentMemory := rfl
@[local cbv_eval] private theorem imageGlobals :
    image.globals = #[{ kind := .uint32, init := .i32 (UInt32.ofNat heapBase) }] := rfl
@[local cbv_eval] private theorem imageData : image.dataSegments = #[] := rfl

open private EncodeIndex.mk EncodeIndex.callTargets EncodeIndex.functionTargets from Fir.Wasm.Emit.Binary
open private linkedDistinct closedLookups localLookup from FirBlueprint.Targets.BinaryRoundTripUnconditional

-- Reuse the checked adapter lookups in place of reducing hash-table internals.
private noncomputable def callTargets : Std.HashMap CallTarget Nat :=
  EncodeIndex.callTargets (buildEncodeIndex image)

private noncomputable def exportTargets : Std.HashMap Lean.Name Nat :=
  EncodeIndex.functionTargets (buildEncodeIndex image)

attribute [local cbv_opaque] buildEncodeIndex buildLocalIndex callTargets exportTargets

@[local cbv_eval] private theorem indexView :
    buildEncodeIndex image = EncodeIndex.mk callTargets exportTargets := by
  unfold callTargets exportTargets
  rfl

@[local cbv_eval] private theorem callIndex (target : CallTarget) :
    callTargets.get? target =
      FirTalos.callIndex? image target :=
  (closedLookups image rfl (linkedDistinct .tobject)).1 target

@[local cbv_eval] private theorem exportIndex (name : Lean.Name) :
    exportTargets.get? name =
      image.functions.findIdx? (·.name == name) :=
  (closedLookups image rfl (linkedDistinct .tobject)).2 name

@[local cbv_eval] private theorem localIndex (f : Function) (name : Lean.Name) :
    (buildLocalIndex f).get? name =
      FirTalos.findFVar? (f.params.toList ++ f.locals.toList) ⟨name⟩ :=
  localLookup f ⟨name⟩


open private checkedFlow checkedFunctions encoderFunctionFlow emittedSections emittedChoices
  encodeValidated_sections from FirBlueprint.Targets.BinaryRoundTrip
open private linkedValid from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

mutual

private def closedInstruction : Instruction → Bool
  | .ret | .unreachable | .br _ => true
  | .ifElse a b => closedProgram a && closedProgram b
  | .loop _ body => closedProgram body
  | _ => false

private def closedProgram : List Instruction → Bool
  | [] => false
  | [i] => closedInstruction i
  | _ :: i :: rest => closedProgram (i :: rest)

end

mutual

private theorem instructionClosed (i : Instruction) (context : CheckContext)
    (stack : Option OperandStack) (flow : Flow)
    (closed : closedInstruction i = true)
    (checked : checkInstruction context stack i = .ok flow) :
    flow.fallthrough = none := by
  cases i with
  | ret | unreachable | br =>
    simp only [checkInstruction] at checked
    repeat' (first | contradiction | (split at checked) |
      (simp only [pure, Except.pure] at checked) |
      (cases checked; rfl))
  | ifElse a b =>
    have ⟨ha, hb⟩ : closedProgram a = true ∧ closedProgram b = true :=
      Bool.and_eq_true_iff.mp closed
    simp only [checkInstruction, Bind.bind, Except.bind] at checked
    generalize h : stack.mapM (fun stk => popKinds context.function.name stk [.uint32]) = input at checked
    cases input with
    | error err => contradiction
    | ok args =>
      cases ha' : checkInstructions context args a with
      | error err => simp [ha'] at checked
      | ok fa =>
        cases hb' : checkInstructions context args b with
        | error err => simp [ha', hb'] at checked
        | ok fb =>
          have ea := programClosed a context args fa ha ha'
          have eb := programClosed b context args fb hb hb'
          simp only [ha', hb', ea, eb, mergeFallthrough,
            pure, Except.pure] at checked
          cases args <;> cases checked <;> rfl
  | loop label body =>
    let nested := { context with labels := { fvarId := label, stack? := stack } :: context.labels }
    simp only [checkInstruction] at checked
    cases h : checkInstructions nested stack body with
    | error err => simp [nested, h, Bind.bind, Except.bind] at checked
    | ok flow' =>
      have dead := programClosed body nested stack flow' closed h
      simp only [← show nested = { context with
        labels := { fvarId := label, stack? := stack } :: context.labels } from rfl,
        h, dead, Bind.bind, Except.bind, pure, Except.pure] at checked
      cases stack <;> cases checked <;> rfl
  | _ => contradiction

private theorem programClosed (is : List Instruction) (context : CheckContext)
    (stack : Option OperandStack) (flow : Flow)
    (closed : closedProgram is = true)
    (checked : checkInstructions context stack is = .ok flow) :
    flow.fallthrough = none := by
  cases is with
  | nil => contradiction
  | cons i rest =>
    rw [checkInstructions_cons] at checked
    cases hi : checkInstruction context stack i with
    | error err => simp [hi, Bind.bind, Except.bind] at checked
    | ok first =>
      cases hr : checkInstructions context first.fallthrough rest with
      | error err => simp [hi, hr, Bind.bind, Except.bind] at checked
      | ok tail =>
        simp only [hi, hr, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at checked
        subst flow
        cases rest with
        | nil =>
          rw [checkInstructions_nil] at hr
          cases hr
          exact instructionClosed i context stack first closed hi
        | cons j rest => exact programClosed (j :: rest) context first.fallthrough tail closed hr

end

private theorem flowClosed (m : Fir.Wasm.Module) (fn : Function)
    (valid : validateFunction m fn = .ok ()) (closed : closedProgram fn.body = true) :
    ∃ flow, encoderFunctionFlow m m.checkIndex fn = .ok flow ∧ flow.fallthrough = none := by
  obtain ⟨flow, hflow⟩ := checkedFlow m fn valid
  exact ⟨flow, hflow, programClosed fn.body _ _ flow closed hflow⟩

private def encodeTerminalBody (m : Fir.Wasm.Module) (fn : Function) :
    Except EncodeError Fir.Wasm.Emit.Bytes := do
  let locals := fn.locals.toList.map fun (_, kind) => encodeU32 1 ++ #[encodeValueType kind.valueType]
  let body ← encodeInstructions (Context.mk m (buildEncodeIndex m) fn (buildLocalIndex fn) []) #[] fn.body
  let payload := encodeVector locals ++ body ++ #[0x00] ++ #[0x0b]
  return encodeU32 payload.size ++ payload

private theorem encodeTerminalBody_eq (m : Fir.Wasm.Module) (fn : Function) (flow : Flow)
    (checked : encoderFunctionFlow m m.checkIndex fn = .ok flow) (closed : flow.fallthrough = none) :
    encodeFunctionBody m m.checkIndex (buildEncodeIndex m) fn = encodeTerminalBody m fn := by
  unfold encodeFunctionBody encodeTerminalBody
  unfold encoderFunctionFlow at checked
  dsimp only at checked ⊢
  simp only [checked, closed, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem mapM_congr' {α β ε : Type} (fs : List α) (f g : α → Except ε β)
    (eq : ∀ x ∈ fs, f x = g x) : fs.mapM f = fs.mapM g := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, eq x (by simp)]
    rw [ih (fun a h => eq a (List.mem_cons_of_mem _ h))]

private theorem imageClosed :
    (linkedCandidate .tobject).functions.toList.all (fun fn => closedProgram fn.body) = true := by
  rw [linkedView]
  cbv

private theorem encodedBodies :
    (linkedCandidate .tobject).functions.toList.mapM
      (encodeFunctionBody (linkedCandidate .tobject) (linkedCandidate .tobject).checkIndex
        (buildEncodeIndex (linkedCandidate .tobject))) =
    (linkedCandidate .tobject).functions.toList.mapM (encodeTerminalBody (linkedCandidate .tobject)) := by
  apply mapM_congr'
  intro fn member
  obtain ⟨flow, checked, closed⟩ := flowClosed _ _ (checkedFunctions _ (linkedValid _ rfl) _ member)
    (List.all_eq_true.mp imageClosed fn member)
  exact encodeTerminalBody_eq _ _ flow checked closed

open private linkedEntry retainedHelpers from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

-- Capture byte literals per function for independent, kernel-checked comparisons.
open Lean in
set_option maxRecDepth 8192 in
private def capturedBodies : List Fir.Wasm.Emit.Bytes := by
  run_tac
    let program ← Fir.Compiler.Lcnf.Reify.readDefinition ``natAddProgram
    let .ok symbolic := lowerSupported program | throwError "could not lower Nat.add"
    let .ok linked := ResidentLinker.linkModule (natAddResidentPolicy symbolic) symbolic
      | throwError "could not link Nat.add"
    let .ok bodies := linked.functions.toList.mapM
        (encodeFunctionBody linked linked.checkIndex (buildEncodeIndex linked))
      | throwError "could not encode Nat.add functions"
    (← Elab.Tactic.getMainGoal).assign (toExpr bodies)

set_option maxRecDepth 8192

set_option maxHeartbeats 190000 in
private theorem code0 :
    encodeTerminalBody image (linkedEntry .tobject) = .ok (capturedBodies[0]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code1 :
    encodeTerminalBody image (retainedHelpers[0]!) = .ok (capturedBodies[1]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code2 :
    encodeTerminalBody image (retainedHelpers[1]!) = .ok (capturedBodies[2]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code3 :
    encodeTerminalBody image (retainedHelpers[2]!) = .ok (capturedBodies[3]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code4 :
    encodeTerminalBody image (retainedHelpers[3]!) = .ok (capturedBodies[4]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code5 :
    encodeTerminalBody image (retainedHelpers[4]!) = .ok (capturedBodies[5]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code6 :
    encodeTerminalBody image (retainedHelpers[5]!) = .ok (capturedBodies[6]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code7 :
    encodeTerminalBody image (retainedHelpers[6]!) = .ok (capturedBodies[7]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code8 :
    encodeTerminalBody image (retainedHelpers[7]!) = .ok (capturedBodies[8]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code9 :
    encodeTerminalBody image (retainedHelpers[8]!) = .ok (capturedBodies[9]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code10 :
    encodeTerminalBody image (retainedHelpers[9]!) = .ok (capturedBodies[10]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code11 :
    encodeTerminalBody image (retainedHelpers[10]!) = .ok (capturedBodies[11]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code12 :
    encodeTerminalBody image (retainedHelpers[11]!) = .ok (capturedBodies[12]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code13 :
    encodeTerminalBody image (retainedHelpers[12]!) = .ok (capturedBodies[13]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code14 :
    encodeTerminalBody image (retainedHelpers[13]!) = .ok (capturedBodies[14]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code15 :
    encodeTerminalBody image (retainedHelpers[14]!) = .ok (capturedBodies[15]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code16 :
    encodeTerminalBody image (retainedHelpers[15]!) = .ok (capturedBodies[16]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code17 :
    encodeTerminalBody image (retainedHelpers[16]!) = .ok (capturedBodies[17]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code18 :
    encodeTerminalBody image (retainedHelpers[17]!) = .ok (capturedBodies[18]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code19 :
    encodeTerminalBody image (retainedHelpers[18]!) = .ok (capturedBodies[19]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code20 :
    encodeTerminalBody image (retainedHelpers[19]!) = .ok (capturedBodies[20]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code21 :
    encodeTerminalBody image (retainedHelpers[20]!) = .ok (capturedBodies[21]!) := by
  cbv

set_option maxHeartbeats 190000 in
private theorem code22 :
    encodeTerminalBody image (retainedHelpers[21]!) = .ok (capturedBodies[22]!) := by
  cbv

private theorem encodeRows {α β ε : Type} {fs : List α} {bs : List β} {encode : α → Except ε β}
    (rows : List.Forall₂ (fun f b => encode f = .ok b) fs bs) : fs.mapM encode = .ok bs := by
  induction rows with
  | nil => rfl
  | cons row _ ih =>
    simp only [List.mapM_cons, row, ih, Bind.bind, Pure.pure, Except.bind, Except.pure]

private theorem terminalCodeRows :
    (linkedCandidate .tobject).functions.toList.mapM (encodeTerminalBody (linkedCandidate .tobject)) =
      .ok capturedBodies := by
  change List.mapM (encodeTerminalBody image) (linkedEntry .tobject :: retainedHelpers.toList) = _
  apply encodeRows (encode := encodeTerminalBody image)
  exact List.Forall₂.cons code0 (
    List.Forall₂.cons code1 (
    List.Forall₂.cons code2 (
    List.Forall₂.cons code3 (
    List.Forall₂.cons code4 (
    List.Forall₂.cons code5 (
    List.Forall₂.cons code6 (
    List.Forall₂.cons code7 (
    List.Forall₂.cons code8 (
    List.Forall₂.cons code9 (
    List.Forall₂.cons code10 (
    List.Forall₂.cons code11 (
    List.Forall₂.cons code12 (
    List.Forall₂.cons code13 (
    List.Forall₂.cons code14 (
    List.Forall₂.cons code15 (
    List.Forall₂.cons code16 (
    List.Forall₂.cons code17 (
    List.Forall₂.cons code18 (
    List.Forall₂.cons code19 (
    List.Forall₂.cons code20 (
    List.Forall₂.cons code21 (
    List.Forall₂.cons code22 (
    List.Forall₂.nil)))))))))))))))))))))))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 6000000 in
private theorem encoded :
    encodeValidated (linkedCandidate .tobject) = .ok bytes := by
  rw [encodeValidated_sections]
  unfold emittedSections emittedChoices
  dsimp only
  rw [encodedBodies, terminalCodeRows]
  simp only [← show image = linkedCandidate .tobject from rfl]
  cbv

end Encode

private theorem capturedResultKind : effectiveDeclarationResultKind? natAddDeclaration = some .tobject := by
  cbv

theorem productionBinary : ProductionBinary (linkedCandidate .tobject) := by
  obtain ⟨kind, compatible, lowered, valid⟩ := validated_symbolicNatAdd
  obtain ⟨fn, _, _, _, functions, _, _, _, _, _, results⟩ :=
    natAddGeneratedLocalRowsOfLowerSupported lowered
  have fnEq : (symbolicNatAdd kind).functions[0]? = some fn := by rw [functions]; rfl
  have row := Option.some.inj fnEq
  subst fn
  rw [capturedResultKind] at results
  change #[kind] = #[AbiKind.tobject] at results
  have : kind = .tobject := by
    exact Option.some.inj (congrArg (fun ks : Array AbiKind => ks[0]?) results)
  subst kind
  exact ⟨⟨_, lowered, linkedByProduction .tobject compatible valid⟩,
    linkedAdapted .tobject compatible, encoded, natAdd_byteSize, natAdd_artifactHeader,
    natAdd_decode, natAdd_decodedImports, natAdd_decodedExport⟩

end FirBlueprint.Targets.ResidentBignumNatAddWasmBytes
