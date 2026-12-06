import FirBlueprint.Targets.ResidentHeapObjectWasmBytesExecution
import FirBlueprint.Targets.BinaryRoundTripUnconditional
import FirBlueprint.Targets.Common

/-! Static certificates for the exact production linker and serialized image. -/

namespace FirBlueprint.Targets.ResidentHeapObjectWasmBytes

open Lean Fir.Wasm Fir.Wasm.Emit
open ScalarFragment.Examples
open BinaryRoundTrip

open private roundTripIR helperIR from FirBlueprint.Targets.ScalarFragmentLowering
open private getTagCallSiteRewrite inlineGetTagObjectLocal inlineGetTagResultLocal
  objectProjectionFunction from Fir.Wasm.Emit.ResidentRuntime
open private toString_eval moduleValidOfRows from
  FirBlueprint.Targets.NatAddResidentLinkedUnconditional

set_option maxRecDepth 8192
set_option pp.maxSteps 180
set_option maxHeartbeats 600000
set_option cbv.maxSteps 600000

private def ctorSymbolic : Fir.Wasm.Function :=
  (ResidentConstructor.constructorFunction 0 (.allocCtor someInfo #[.tobject] .tobject)).toOption.getD default

private def projectionSymbolic : Fir.Wasm.Function :=
  (objectProjectionFunction 0 .tobject).toOption.getD default

private def entrySymbolic : Fir.Wasm.Function := {
  roundTripIR with
  body := [
    .localGet ⟨`input⟩, .call (.declaration ResidentScalarBox.boxUInt64Name), .localSet ⟨`boxed⟩,
    .localGet ⟨`boxed⟩, .call (.declaration (ResidentConstructor.constructorName 0)), .localSet ⟨`option⟩,
    .localGet ⟨`option⟩, .call (.declaration roundTripHelper), .localSet ⟨`answer⟩,
    .localGet ⟨`answer⟩, .ret] }

private def helperSymbolic : Fir.Wasm.Function := {
  helperIR with
  locals := helperIR.locals ++ getTagCallSiteRewrite.locals
  body :=
    let obj := inlineGetTagObjectLocal
    let res := inlineGetTagResultLocal
    [.localGet ⟨`input⟩, .localSet obj, .localGet obj, .i32Const .uint32 1, .i32And,
      .ifElse [.localGet obj, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64, .localSet res]
        [.localGet obj, .i32Load .uint32 0, .i32Const .uint32 1, .i32Eq,
          .ifElse [.localGet obj, .i32Load .uint32 16, .i64ExtendI32U .uint64, .localSet res]
            [.localGet obj, .call (.declaration ResidentRuntime.getTagName), .localSet res]],
      .localGet res, .i64Const .uint64 1, .i64Eq,
      .ifElse [
        .localGet ⟨`input⟩, .call (.declaration projectionSymbolic.name), .localSet ⟨`field⟩,
        .localGet ⟨`field⟩, .call (.declaration ResidentScalarBox.unboxUInt64Name), .localSet ⟨`unboxed⟩,
        .localGet ⟨`unboxed⟩, .ret]
        [.i64Const .uint64 0, .localSet ⟨`zero⟩, .localGet ⟨`zero⟩, .ret]] }

/-- The expected closed resident image, checked through adaptation and serialization. -/
def linked : Fir.Wasm.Module := {
  functions := #[entrySymbolic, helperSymbolic, ResidentRuntime.getTagFunction, projectionSymbolic,
    ResidentAllocator.frontierFunction 0, ResidentAllocator.setFrontierFunction 0,
    ResidentAllocator.rewindFunction 0, ResidentAllocator.allocateFunction 0, ctorSymbolic,
    ResidentScalarBox.boxUInt64Function, ResidentScalarBox.unboxUInt64Function]
  imports := #[]
  exports := #[roundTripEntry] ++ ResidentLinker.allocatorExports
  initializers := #[]
  runtimeOperations := #[]
  globals := #[{ kind := .uint32, init := .i32 (UInt32.ofNat Fir.Wasm.Concrete.heapBase) }]
  memory := some ResidentRuntime.residentMemory }

-- An executable check ties the image to the production bytes across the
-- opaque tag and projection rewrites. The kernel certificates below start
-- from the explicitly constructed image.
#guard match ResidentLinker.linkModule
    (ResidentLinker.closedApplicationAvailablePolicy roundTripSymbolic #[roundTripEntry])
    roundTripSymbolic with
  | .error _ => false
  | .ok image =>
    match encodeValidated image, encodeValidated linked with
    | .ok actual, .ok expected => actual == expected
    | _, _ => false

attribute [local cbv_eval] toString_eval

section SymbolicValidation

private theorem validateRows (m : Fir.Wasm.Module) (rows : List Fir.Wasm.Function)
    (each : ∀ f ∈ rows, validateFunction m f = .ok ()) :
    rows.forM (validateFunction m) = .ok () := by
  induction rows with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forM_eq_forM, List.forM_cons, each f (List.mem_cons_self ..),
      Bind.bind, Except.bind]
    exact ih fun g h => each g (List.mem_cons_of_mem _ h)

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] Std.HashMap.get?_insert Std.HashMap.get?_emptyWithCapacity
  Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity
  Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity
  Std.HashMap.getElem?_insertIfNew Std.HashMap.contains_insertIfNew
  Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity

private theorem linkedShape : validateModuleShape linked = .ok () := by cbv

theorem linkedValid : validateModule linked = .ok () := by
  refine moduleValidOfRows _ linkedShape (by cbv) (validateRows _ _ ?_)
  intro f h
  change f ∈ [entrySymbolic, helperSymbolic, ResidentRuntime.getTagFunction, projectionSymbolic,
    ResidentAllocator.frontierFunction 0, ResidentAllocator.setFrontierFunction 0,
    ResidentAllocator.rewindFunction 0, ResidentAllocator.allocateFunction 0, ctorSymbolic,
    ResidentScalarBox.boxUInt64Function, ResidentScalarBox.unboxUInt64Function] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    as_aux_lemma => cbv

end SymbolicValidation

open private IndexAgreement IndexAgreement.mk from FirBlueprint.Targets.BinaryRoundTrip
open private localLookup closedLookups closedFit controlFits controlsFit from
  FirBlueprint.Targets.BinaryRoundTripUnconditional

private theorem linkedDistinct : (linked.functions.toList.map Fir.Wasm.Function.name).Nodup := by
  apply of_decide_eq_true
  cbv

private theorem linkedIndices : ModuleIndexAgreement linked := by
  obtain ⟨calls, names⟩ := closedLookups linked rfl linkedDistinct
  constructor
  · intro fn _
    exact IndexAgreement.mk (localLookup fn) calls
  · intro n hn
    have allExports : linked.exports.toList.all
        (fun n => (linked.functions.findIdx? (·.name == n)).isSome) = true := by cbv
    obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allExports n hn)
    exact ⟨i, found, (names n).trans (by simpa only [show linked.imports.size = 0 from rfl,
      Nat.zero_add] using found)⟩

attribute [local cbv_eval] controlFits.eq_def controlsFit.eq_def
  instructionByteBound.eq_def instructionsByteBound.eq_def

private theorem linkedFit : ModuleInstructionsFit linked := by
  intro fn h
  have small : linked.functions.toList.all (fun fn =>
      decide (fn.params.size + fn.locals.size < 2 ^ 32) && controlsFit 0 fn.body) = true := by cbv
  have ⟨loc, safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp small fn h)
  exact closedFit linked fn rfl (of_decide_eq_true loc) (by decide)
    (closedLookups linked rfl linkedDistinct).1 safe

private theorem linkedBounds : ModuleByteBounds linked := by
  constructor <;> as_aux_lemma => cbv

/- The quotation supplies a candidate only. The adapter equations and validator
below are checked in Lean independently of the executable quotation. -/
open Lean.Elab Lean.Elab.Tactic in
private def physical : Wasm.Module := by
  run_tac
    let .ok result := FirTalos.adapt linked | throwError "could not construct adapter witness"
    let term ← ofExcept <| Parser.runParserCategory (← getEnv) `term
      ((repr result.wasmModule).pretty 1000000)
    let witness ← Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Term.synthesizeSyntheticMVarsNoPostponing
    (← getMainGoal).assign (← instantiateMVars witness)

private theorem adaptedRows :
    List.Forall₂ (fun f g => FirTalos.function linked f = .ok g)
      linked.functions.toList physical.funcs := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))))))) <;>
    as_aux_lemma => cbv

private theorem mapM_forall₂ {α β ε : Type} {fs : List α} {gs : List β} {f : α → Except ε β}
    (rows : List.Forall₂ (fun a b => f a = .ok b) fs gs) : fs.mapM f = .ok gs := by
  induction rows with
  | nil => rfl
  | cons row _ ih => simp only [List.mapM_cons, row, ih, Bind.bind, Except.bind, pure, Except.pure]

def target : FirTalos.AdaptedModule := {
  wasmModule := physical
  sourceMap := {
    functionOrigins := linked.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      linked.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }

private theorem physicalValid : physical.validate = .ok () := by cbv

theorem adapted : FirTalos.adapt linked = .ok target := by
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
  simp only [FirTalos.adapt, linkedValid, mapM_forall₂ adaptedRows,
    Bind.bind, Except.bind, pure, Except.pure, layout, physicalValid]
  rfl

open private checkedFunctions functionRows cost_le_sum emitted_moduleChoices moduleChain
  assembleModule binarySections encodeValidated_sections
  encoderFunctionFlow from FirBlueprint.Targets.BinaryRoundTrip
open private assemble Sections Sections.globals Sections.imports from FirBlueprint.Targets.WasmBinaryDecoder

private theorem assemble_globals {sections : Sections} {m : Wasm.Module}
    (assembled : assemble sections = .ok m) (imports : Sections.imports sections = []) :
    m.globals = Sections.globals sections := by
  simp only [assemble, imports, List.filterMap_nil, List.unzip_nil, List.nil_append,
    Bind.bind, Except.bind, pure, Except.pure] at assembled
  repeat' (split at assembled <;> try contradiction)
  cases assembled
  rfl

private theorem decodedGlobals {bytes : ByteArray} {decoded : Wasm.Module}
    (encoded : encodeValidated linked = .ok bytes)
    (decode : WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded) :
    decoded.globals.map (·.init) = physical.globals.map (·.init) := by
  obtain ⟨gs, mapped, _⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  obtain ⟨rs, fs, _, code, rows⟩ := functionRows linked _ gs mapped
    (checkedFunctions linked linkedValid) linkedIndices.functions linkedFit
    (fun f hf => Nat.lt_of_le_of_lt (by have := cost_le_sum functionByteBound hf; omega) linkedBounds.code)
  have fields := emitted_moduleChoices linked rs linkedIndices fs code
  have chain := moduleChain linked rs linkedIndices linkedBounds fs
    (fun r hr => ⟨(rows r hr).1, (rows r hr).2.1⟩)
  obtain ⟨decoded', assembled, _, _, _, _⟩ := assembleModule linked rs fs (Or.inl rfl)
  have result := (encodeValidated_sections linked).trans (congrArg (Except.map _) fields)
  have decodedEq := decodeModule_production _ _ _ _ _ result fields chain assembled
  rw [Except.ok.inj (result.symm.trans encoded), decode] at decodedEq
  rw [← Except.ok.inj decodedEq] at assembled
  rw [assemble_globals assembled rfl]
  cbv

private theorem decodedFunction
    {decoded : Wasm.Module}
    (rows : ∀ (i : Nat) (g : Wasm.Function), physical.funcs[i]? = some g →
      ∃ (fn : Fir.Wasm.Function) (prog : Wasm.Program) (flow : Fir.Wasm.Flow), linked.functions[i]? = some fn ∧
        FirTalos.instructions linked fn [] fn.body = .ok prog ∧
        encoderFunctionFlow linked linked.checkIndex fn = .ok flow ∧
        g.body = prog ++ FirTalos.functionTerminal linked fn ∧
        decoded.funcs[i]? = some {g with
          typeIdx := some (linked.imports.size + i)
          body := prog ++ if flow.fallthrough.isNone then [.unreachable] else []})
    {i : Nat} {f : Fir.Wasm.Function} {g : Wasm.Function} {p : Wasm.Program}
    (source : linked.functions[i]? = some f) (adaptedRow : physical.funcs[i]? = some g)
    (body : FirTalos.instructions linked f [] f.body = .ok p)
    (dead : (encoderFunctionFlow linked linked.checkIndex f).toOption.any
      (·.fallthrough.isNone) = true) :
    decoded.funcs[i]? = some {g with typeIdx := some i, body := p ++ [.unreachable]} := by
  obtain ⟨fn, prog, flow, found, instr, flowOk, _, decodedRow⟩ := rows i g adaptedRow
  rw [source] at found
  cases found
  rw [body] at instr
  cases instr
  rw [flowOk] at dead
  change flow.fallthrough.isNone = true at dead
  simpa only [show linked.imports.size = 0 from rfl, Nat.zero_add, dead, ↓reduceIte] using decodedRow

theorem linkedBinary :
    ∃ bytes decoded,
      encodeValidated linked = .ok bytes ∧
      bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ∧
      WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded ∧
      decoded.imports = [] ∧ decoded.memory = target.wasmModule.memory ∧
      decoded.findExport roundTripEntry.toString = some 0 ∧
      Nonempty (RoundTripInstallation linked decoded) ∧
      FirTalos.Concrete.ResidentAllocatorRel Fir.Wasm.Concrete.MemoryState.initial
        (FirTalos.Concrete.initialStore linked decoded) 0 ∧
      1 ≤ (FirTalos.Concrete.initialStore linked decoded).memoryCap decoded 0 := by
  obtain ⟨bytes, decoded, encoded, header, decode, imports, exports, _, rows⟩ :=
    decodeModule_encodeValidated linked target linkedValid adapted linkedIndices linkedFit linkedBounds (Or.inl rfl)
  have memory := (decodeModule_encodeValidated_memory linked target linkedValid adapted
    linkedIndices linkedFit linkedBounds (Or.inl rfl) encoded decode).1
  have closed : decoded.imports = [] := imports.trans rfl
  have globals := decodedGlobals encoded decode
  have exportFound : decoded.findExport roundTripEntry.toString = some 0 := by
    unfold Wasm.Module.findExport
    rw [exports]
    rfl
  refine ⟨bytes, decoded, encoded, header, decode, closed, memory, exportFound, ?_, ?_, ?_⟩
  · let row := @decodedFunction decoded rows
    have ctorBody : FirTalos.instructions linked ctorSymbolic [] ctorSymbolic.body =
        .ok (singleObjectConstructorBody someInfo 7) := by cbv
    let ctor : ConstructorAllocationInstallation linked decoded someInfo := {
      ordinal := 0, symbolic := ctorSymbolic, idx := 8, allocator := 7,
      typeIdx := some 8, suffix := [.unreachable], singleObject := ⟨rfl, rfl, rfl⟩,
      generated := by cbv, adapted := ctorBody, noImport := by simp [closed],
      found := by
        rw [closed]
        exact row (i := 8) rfl rfl ctorBody (by cbv) }
    refine ⟨{
      closed
      memory32 := by rw [Wasm.Module.memIs64, memory]; rfl
      entry := row (i := 0) rfl rfl (by cbv) (by cbv)
      helper := row (i := 1) rfl rfl (by cbv) (by cbv)
      projection := row (i := 3) rfl rfl (by cbv) (by cbv)
      allocator := row (i := 7)
        (g := FirTalos.Concrete.ResidentAllocator.allocateTargetFunction linked 0 [])
        rfl (by cbv) (by cbv) (by cbv)
      ctor
      ctorIndex := rfl
      ctorAllocator := rfl
      box := row (i := 9)
        (g := FirTalos.Concrete.ResidentScalarBox.boxUInt64TargetFunction 7 [])
        rfl rfl (by cbv) (by cbv)
      unbox := row (i := 10)
        (g := FirTalos.Concrete.ResidentScalarBox.unboxUInt64TargetFunction [])
        rfl rfl (by cbv) (by cbv) }⟩
  · apply FirTalos.Concrete.ResidentAllocatorRel.initial
    · show (decoded.initialStore (α := FirTalos.Concrete.Host)).mem = Wasm.Mem.empty 1
      simp only [Wasm.Module.initialStore, memory]
      rfl
    · show (decoded.globals.map (·.init))[0]? = _
      rw [globals]
      rfl
  · simp only [Wasm.Store.memoryCap, FirTalos.Concrete.initialStore, Wasm.Module.initialStore, memory]
    change 1 ≤ Wasm.Module.memoryHardCap
    decide

end FirBlueprint.Targets.ResidentHeapObjectWasmBytes
