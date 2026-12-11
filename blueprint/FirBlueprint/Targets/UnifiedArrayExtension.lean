import FirBlueprint.Targets.UnifiedNamedExecution
import FirBlueprint.Targets.CapturedRealAlgorithms

/-! The six-axis compiler spine applied to the unchanged Lean captures and to
dynamic arrays, including a program that composes an array with every other axis. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirTalos (AdaptedModule)
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets (NatArgument)
open FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.CapturedObjectFamilyPrograms
open FirBlueprint.Targets.CapturedRealAlgorithms
open FirBlueprint.Targets.ObjectFamilyRCFragment (RCExecutionBudget ObjectFamilyRCProgram)
open FirBlueprint.Targets.ArrayFragment FirBlueprint.Targets.ArrayFragment.Examples
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private CoreProgram.namesUnique CoreProgram.exportsUnique CoreProgram.entry
  from FirBlueprint.Targets.ObjectFamilyRCFragment
open private affineSource lengthSource sumSource TemporaryNat.argument affineAdmission lengthAdmission sumAdmission
  from FirBlueprint.Targets.CapturedRealAlgorithms
open private declarationRequest natRequest from FirBlueprint.Targets.UnifiedFragmentExecution
open private FirTalos.Concrete.declarationName_of_findDecl? from FirTalos.ConcreteReuseCapacityCacheCorrectness
open private arrayOperation buildPushTwoSizeDecl buildTwoBudget
  pushAndReadBackDecl readBackBudget from FirBlueprint.Targets.ArrayFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.ArrayExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem admitCapture {program entry} (source : ObjectFamilyRCProgram program entry)
    (checked : ∀ decl ∈ program.decls.toList, checkUnifiedDecl program decl = true) :
    UnifiedProgram program entry :=
  ⟨CoreProgram.namesUnique source.1, CoreProgram.exportsUnique source.1, CoreProgram.entry source.1,
    source.2.2, checked⟩

theorem capturedAffineNat_unifiedProgram : UnifiedProgram capturedAffineNat ``sourceAffineNat := by
  apply admitCapture affineAdmission
  intro decl member
  change decl ∈ [affineDecl, affineAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> cbv

theorem capturedRecursiveLength_unifiedProgram :
    UnifiedProgram capturedRecursiveLength ``sourceRecursiveLength := by
  apply admitCapture lengthAdmission
  intro decl member
  change decl ∈ [recursiveLengthDecl, lengthAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> cbv

theorem capturedListSum_unifiedProgram : UnifiedProgram capturedListSum ``sourceListSum := by
  apply admitCapture sumAdmission
  intro decl member
  change decl ∈ [sumDecl, sumAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> cbv

private theorem unifiedNatLiteral {program runtime env decl n} (source : decl.value = .lit (.nat n)) :
    UnifiedLetExecution program runtime env decl (literal runtime (.nat n)).1
      (literal runtime (.nat n)).2 (naturalAllocationBytes n) := by
  simpa only [directLetAllocationCost, source] using
    (UnifiedLetExecution.lit (program := program) (runtime := runtime) (env := env) source)

private theorem natAddRequest {decl : LCNF.Decl .impure}
    (name : decl.name = ``Nat.add)
    (params : decl.params.map (·.type) = #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject])
    (result : decl.type = LCNF.ImpureType.tobject) (left right : Value) :
    declarationRequest decl #[left, right] = NatFragment.additionRequest left right := by
  simp only [declarationRequest, name, params, result]
  rfl

/-- Keep the captures' exact source traces, including recursive calls and
releases of temporary natural objects. -/
private theorem ofRCExecution {program runtime env body final value bytes}
    (addMetadata : ∀ {decl}, program.findDecl? ``Nat.add = some decl →
      decl.params.map (·.type) = #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject] ∧
        decl.type = LCNF.ImpureType.tobject)
    (run : RCExecutionBudget program runtime env body final value bytes) :
    UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes := by
  induction run with
  | ret found => exact .ret found
  | literal source _ ih => exact .letBind (unifiedNatLiteral source) ih
  | ctor source args allocated _ ih => exact .letBind (.ctor source args allocated) ih
  | proj source found projected _ ih =>
    simpa only [Nat.zero_add] using UnifiedExecutionBudget.letBind (.proj source found projected) ih
  | caseOf selected _ ih => exact .cases selected ih
  | call source operands found code _ bound _ _ callee tail =>
    have name := FirTalos.Concrete.declarationName_of_findDecl? found
    subst name
    exact .call source operands found code bound callee tail
  | add source operands found external _ left right _ ih =>
    have name := FirTalos.Concrete.declarationName_of_findDecl? found
    obtain ⟨params, result⟩ := addMetadata found
    have head := UnifiedLetExecution.natExternal (op := .add)
      (source.trans (congrArg (fun n => (show LCNF.LetValue .impure from .fap n _)) name.symm))
      operands (by simpa only [name] using found) external (by rw [name]; rfl) left right
    simp only [natRequest, natAddRequest name params result, NatOperation.evaluate, naturalResponse, naturalBytes] at head
    exact .letBind head ih
  | inc found updated fits _ ih => exact .inc found updated fits ih
  | dec found updated _ ih => exact .dec found updated ih


private abbrev Compiles (program : ImpureProgram) (symbolic : Fir.Wasm.Module)
    (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts) : Prop :=
  lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
    FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts

/-- The captured affine body computes its result for every pair of related
natural operands with sufficient allocation space, including heap naturals. -/
theorem capturedAffineNat_unifiedEndToEnd (a b : Nat)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {w : RefinementWitness}
    {av bv : Value} {aw bw : Word32}
    (state : ExecutionState unifiedProvider runtime initial w (affineBytes a b))
    (aInput : NatArgument runtime av a) (bInput : NatArgument runtime bv b)
    (aWord : ValueRel w .tobject (.word32 aw) av) (bWord : ValueRel w .tobject (.word32 bw) bv) :
    ∃ symbolic target hosts, Compiles capturedAffineNat symbolic target hosts ∧
      ReturnsNatural target hosts ``sourceAffineNat initial
        [physicalOfLane (.word32 bw), physicalOfLane (.word32 aw)] ((a + b) + (a + 1)) := by
  obtain ⟨final, value, natural, trace⟩ := affineSource aInput bInput state.related.heap.locationsBeforeNext
  have run := ofRCExecution (fun found => by
    obtain rfl := Option.some.inj (found.symm.trans affineAddDecl.findDecl)
    exact ⟨by cbv, by cbv⟩) trace.execution
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, returns⟩ :=
    unifiedEndToEndPreservation (inputValues := #[av, bv]) (paramKinds := #[.tobject, .tobject])
      (resultKind := .tobject) (physicalArgs := [physicalOfLane (.word32 bw), physicalOfLane (.word32 aw)])
      capturedAffineNat_unifiedProgram state.clear state.installed state.related state.objects state.tables
      state.budget affineDecl.findDecl affineDecl.body rfl (by cbv) (.cons (.word32 aWord) (.cons (.word32 bWord) .nil))
      (by cbv) run
  exact ⟨symbolic, target, hosts, ⟨lowered, validated, adapted, resolved⟩, final, value, natural, returns⟩

/-- The captured Lean 4.37 RC1 recursive length export returns the length of
every related finite list for which the execution's allocation charge fits. -/
theorem capturedRecursiveLength_unifiedEndToEnd (xs : List Nat)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {w : RefinementWitness}
    {input : Value} {word : Word32}
    (state : ExecutionState unifiedProvider runtime initial w (lengthBytes xs))
    (encoded : EncodedNatList runtime input xs) (operand : ValueRel w .tobject (.word32 word) input) :
    ∃ symbolic target hosts, Compiles capturedRecursiveLength symbolic target hosts ∧
      ReturnsNatural target hosts ``sourceRecursiveLength initial [physicalOfLane (.word32 word)] xs.length := by
  obtain ⟨final, value, _, _, natural, trace⟩ := lengthSource encoded state.related.heap.locationsBeforeNext
  have run := ofRCExecution (fun found => by
    obtain rfl := Option.some.inj (found.symm.trans lengthAddDecl.findDecl)
    exact ⟨by cbv, by cbv⟩) trace.execution
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, returns⟩ :=
    unifiedEndToEndPreservation (inputValues := #[input]) (paramKinds := #[.tobject])
      (resultKind := .tobject) (physicalArgs := [physicalOfLane (.word32 word)])
      capturedRecursiveLength_unifiedProgram state.clear state.installed state.related state.objects state.tables
      state.budget recursiveLengthDecl.findDecl recursiveLengthDecl.body rfl (by cbv) (.cons (.word32 operand) .nil)
      (by cbv) run
  exact ⟨symbolic, target, hosts, ⟨lowered, validated, adapted, resolved⟩, final, value,
    TemporaryNat.argument natural, returns⟩

/-- The captured Lean 4.37 RC1 recursive sum export returns the sum for every
related finite list of naturals with sufficient allocation space. -/
theorem capturedListSum_unifiedEndToEnd (xs : List Nat)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {w : RefinementWitness}
    {input : Value} {word : Word32}
    (state : ExecutionState unifiedProvider runtime initial w (sumBytes xs))
    (encoded : EncodedNatList runtime input xs) (operand : ValueRel w .tobject (.word32 word) input) :
    ∃ symbolic target hosts, Compiles capturedListSum symbolic target hosts ∧
      ReturnsNatural target hosts ``sourceListSum initial [physicalOfLane (.word32 word)] xs.sum := by
  obtain ⟨final, value, _, _, natural, trace⟩ := sumSource encoded state.related.heap.locationsBeforeNext
  have run := ofRCExecution (fun found => by
    obtain rfl := Option.some.inj (found.symm.trans sumAddDecl.findDecl)
    exact ⟨by cbv, by cbv⟩) trace.execution
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, returns⟩ :=
    unifiedEndToEndPreservation (inputValues := #[input]) (paramKinds := #[.tobject])
      (resultKind := .tobject) (physicalArgs := [physicalOfLane (.word32 word)])
      capturedListSum_unifiedProgram state.clear state.installed state.related state.objects state.tables
      state.budget sumDecl.findDecl sumDecl.body rfl (by cbv) (.cons (.word32 operand) .nil) (by cbv) run
  exact ⟨symbolic, target, hosts, ⟨lowered, validated, adapted, resolved⟩, final, value,
    TemporaryNat.argument natural, returns⟩

private theorem ofArrayCall {program runtime env decl target name args data values response cost}
    (source : decl.value = .fap name args) (operands : evalArgs env args = .ok values)
    (found : program.findDecl? name = some target) (external : target.value = .extern data)
    (step : ArrayExternalBudget runtime name values response cost) :
    UnifiedLetExecution program runtime env decl
      (semanticExternalRuntimeAfter ((arrayOperation name target).request values) runtime response)
      response.value cost := by
  have same := FirTalos.Concrete.declarationName_of_findDecl? found
  have source' : decl.value = .fap target.name args := by simpa only [same] using source
  have found' : program.findDecl? target.name = some target := by simpa only [same] using found
  have request : (arrayOperation name target).request values = declarationRequest target values := by
    simp [arrayOperation, FirTalos.ExternalOperation.request, declarationRequest, same]
  rw [request]
  have array {op} (named : ArrayOperation.ofName name = some op)
      (step : ArrayExternalBudget runtime name values response cost) :
      UnifiedLetExecution program runtime env decl (semanticExternalRuntimeAfter
        (declarationRequest target values) runtime response) response.value cost :=
    .arrayExternal source' operands found' external
      (by simpa only [same] using named) (by simpa only [same] using step)
  cases step with
  | empty natural => exact array (op := .emptyWithCapacity) rfl (.empty natural)
  | push live ordinary unique spare changed => exact array (op := .push) rfl (.push live ordinary unique spare changed)
  | size live => exact array (op := .size) rfl (.size live)
  | get live index fits retained => exact array (op := .get!Internal) rfl (.get live index fits retained)
  | add left right =>
    exact .natExternal (op := .add) source' operands found' external (by rw [same]; rfl) left right

private theorem ofArrayExecution {program runtime env body final value bytes}
    (run : ArrayExecutionBudget program runtime env body final value bytes) :
    UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes := by
  induction run with
  | ret found => exact .ret found
  | literal source _ ih => exact .letBind (unifiedNatLiteral source) ih
  | ctor source args allocated _ ih => exact .letBind (.ctor source args allocated) ih
  | proj source found projected _ ih =>
    simpa only [Nat.zero_add] using UnifiedExecutionBudget.letBind (.proj source found projected) ih
  | caseOf selected _ ih => exact .cases selected ih
  | call source operands found code _ bound _ _ callee tail =>
    have name := FirTalos.Concrete.declarationName_of_findDecl? found
    subst name
    exact .call source operands found code bound callee tail
  | external source operands found external _ _ step _ ih =>
    exact .letBind (ofArrayCall source operands found external step) ih

/-- Two pushes into a new capacity-four array return size two, including when
either input is a related heap object. -/
theorem buildPushTwoSize_unifiedEndToEnd
    {runtime : RuntimeState} {initial : Wasm.Store Host} {w : RefinementWitness}
    {a b : Value} {aw bw : Word32}
    (state : ExecutionState unifiedProvider runtime initial w (residentArrayAllocationBytes 4))
    (aWord : ValueRel w .tobject (.word32 aw) a) (bWord : ValueRel w .tobject (.word32 bw) b) :
    ∃ symbolic target hosts, Compiles buildPushTwoSizeProgram symbolic target hosts ∧
      ∃ final, ConcreteExportTerminatesWith hosts.env target.wasmModule buildPushTwoSizeEntry.toString
        initial [physicalOfLane (.word32 bw), physicalOfLane (.word32 aw)]
        (RefinedReturnPost final (.object (.tagged 2)) .tobject []) := by
  obtain ⟨final, trace⟩ := buildTwoBudget runtime a b
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, returns⟩ :=
    unifiedEndToEndPreservation (decl := buildPushTwoSizeDecl) (inputValues := #[a, b])
      (paramKinds := #[.tobject, .tobject]) (resultKind := .tobject)
      (physicalArgs := [physicalOfLane (.word32 bw), physicalOfLane (.word32 aw)])
      (show UnifiedProgram buildPushTwoSizeProgram buildPushTwoSizeEntry by
        apply (checkUnifiedProgram_iff _ _).mp
        cbv)
      state.clear state.installed state.related state.objects state.tables state.budget
      rfl rfl rfl (by cbv) (.cons (.word32 aWord) (.cons (.word32 bWord) .nil)) (by cbv) (ofArrayExecution trace)
  exact ⟨symbolic, target, hosts, ⟨lowered, validated, adapted, resolved⟩, final, returns⟩

/-- An in-bounds get!Internal returns the tagged value pushed into the fresh array. -/
theorem pushAndReadBack_unifiedEndToEnd (a : UInt64)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {w : RefinementWitness} {word : Word32}
    (state : ExecutionState unifiedProvider runtime initial w (residentArrayAllocationBytes 4))
    (operand : ValueRel w .tobject (.word32 word) (.object (.tagged a))) :
    ∃ symbolic target hosts, Compiles pushAndReadBackProgram symbolic target hosts ∧
      ∃ final, ConcreteExportTerminatesWith hosts.env target.wasmModule pushAndReadBackEntry.toString
        initial [physicalOfLane (.word32 word)] (RefinedReturnPost final (.object (.tagged a)) .tobject []) := by
  obtain ⟨final, trace⟩ := readBackBudget runtime a
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, returns⟩ :=
    unifiedEndToEndPreservation (decl := pushAndReadBackDecl) (inputValues := #[.object (.tagged a)])
      (paramKinds := #[.tobject]) (resultKind := .tobject) (physicalArgs := [physicalOfLane (.word32 word)])
      (show UnifiedProgram pushAndReadBackProgram pushAndReadBackEntry by
        apply (checkUnifiedProgram_iff _ _).mp
        cbv)
      state.clear state.installed state.related state.objects state.tables state.budget
      rfl rfl rfl (by cbv) (.cons (.word32 operand) .nil) (by cbv) (ofArrayExecution trace)
  exact ⟨symbolic, target, hosts, ⟨lowered, validated, adapted, resolved⟩, final, returns⟩

section Mixed

open private validationExternals from Fir.Validation.LCNF

open LCNF.ImpureType (tobject uint64)
open private emptyDecl pushDecl sizeDecl getDecl param letValue from FirBlueprint.Targets.ArrayFragmentPreservation
open private natImport someInfo letBind from FirBlueprint.Targets.UnifiedFragmentAcceptance

private def mixedJoin : LCNF.FunDecl .impure :=
  .mk ⟨`done⟩ `done #[param `selected uint64] uint64 (.return ⟨`selected⟩)

private def mixedBody : LCNF.Code .impure :=
  letValue `capacity (.lit (.nat 4)) <|
  letValue `zero (.lit (.nat 0)) <|
  letValue `boxed (.box uint64 ⟨`input⟩) <|
  letValue `empty (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩]) <|
  letValue `first (.fap ``Array.push #[.erased, .fvar ⟨`empty⟩, .fvar ⟨`zero⟩]) <|
  letValue `size (.fap ``Array.size #[.erased, .fvar ⟨`first⟩]) <|
  letValue `second (.fap ``Array.push #[.erased, .fvar ⟨`first⟩, .fvar ⟨`boxed⟩]) <|
  letValue `index (.fap ``Nat.add #[.fvar ⟨`size⟩, .fvar ⟨`zero⟩]) <|
  letValue `read (.fap ``Array.get!Internal #[.erased, .fvar ⟨`zero⟩, .fvar ⟨`second⟩, .fvar ⟨`index⟩]) <|
  .inc ⟨`read⟩ 1 true false <| .dec ⟨`read⟩ 1 true false none <|
  letValue `wrapped (.ctor someInfo #[.fvar ⟨`read⟩]) <|
  letValue `field (.oproj 0 ⟨`wrapped⟩) <|
  letBind `result uint64 (.unbox ⟨`field⟩) <|
  .jp mixedJoin (.jmp mixedJoin.fvarId #[.fvar ⟨`result⟩])

def mixedArrayScalarJoinRCEntry : Name := `mixedArrayScalarJoinRC

private def mixedDecl : LCNF.Decl .impure :=
  { name := mixedArrayScalarJoinRCEntry, type := uint64, inlineAttr? := none, levelParams := [],
    params := #[param `input uint64], value := .code mixedBody }

def mixedArrayScalarJoinRCProgram : ImpureProgram :=
  ⟨#[mixedDecl, emptyDecl, pushDecl, sizeDecl, getDecl, natImport ``Nat.add tobject]⟩

theorem mixedArrayScalarJoinRC_unifiedProgram :
    UnifiedProgram mixedArrayScalarJoinRCProgram mixedArrayScalarJoinRCEntry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

private abbrev mixedBytes :=
  boxScalarAllocationBytes + (residentArrayAllocationBytes 4 + constructorAllocationBytes someInfo)

open private evalOne from FirBlueprint.Targets.CoreFragmentPreservation

private theorem mixedReturn {x : UInt64} {runtime : RuntimeState} {env : Env}
    (result : lookup env ⟨`result⟩ = some (.scalar (.uint64 x))) :
    UnifiedExecutionBudget mixedArrayScalarJoinRCProgram [] runtime env
      (.jp mixedJoin (.jmp mixedJoin.fvarId #[.fvar ⟨`result⟩]))
      runtime (.returned (.scalar (.uint64 x))) 0 := by
  refine .catch (middle := runtime) (destination := bind env ⟨`selected⟩ (.scalar (.uint64 x)))
    (entryBytes := 0) (bodyBytes := 0) (.jump rfl (evalOne result) rfl) ?_
  exact .ret (lookup_bind_self ..)

private theorem mixedExecution (x : UInt64) :
    ∃ final, UnifiedExecutionBudget mixedArrayScalarJoinRCProgram [] {}
      [(⟨`input⟩, .scalar (.uint64 x))] mixedBody final (.returned (.scalar (.uint64 x))) mixedBytes := by
  let zero : Value := .object (.tagged 0)
  let one : Value := .object (.tagged 1)
  let boxed : Value := .object (.heap 0)
  let array : Value := .object (.heap 1)
  let before := semanticBoxResult {} (.uint64 x)
  let empty := semanticExternalRuntimeAfter (declarationRequest emptyDecl #[.erased, .object (.tagged 4)])
    before (semanticEmptyArrayResponse before 4)
  let firstCell := semanticArrayCell #[zero] 4
  let first := semanticExternalRuntimeAfter (declarationRequest pushDecl #[.erased, array, zero])
    empty (arrayExternalResponse { empty with heap := (1, firstCell) :: before.heap } array)
  let sized := semanticExternalRuntimeAfter (declarationRequest sizeDecl #[.erased, array])
    first (semanticNaturalExternalResponse first 1)
  let secondCell := semanticArrayCell #[zero, boxed] 4
  let second := semanticExternalRuntimeAfter (declarationRequest pushDecl #[.erased, array, boxed])
    sized (arrayExternalResponse { sized with heap := (1, secondCell) :: before.heap } array)
  let indexed := NatFragment.additionRuntime second one zero 1
  let retained := (incValue indexed boxed 1 true).toOption.getD indexed
  let read := semanticExternalRuntimeAfter (declarationRequest getDecl #[.erased, zero, array, one])
    indexed (arrayExternalResponse retained boxed)
  let incremented := (incValue read boxed 1 true).toOption.getD read
  let released := (decValue incremented boxed 1 true).toOption.getD incremented
  let final := semanticConstructorResult released someInfo #[boxed]
  have emptyLive : LiveArray empty 1 (semanticArrayCell #[] 4) #[] 4 := ⟨rfl, rfl, rfl, by decide⟩
  have firstLive : LiveArray first 1 firstCell #[zero] 4 := ⟨rfl, rfl, rfl, by decide⟩
  have sizedLive : LiveArray sized 1 firstCell #[zero] 4 := ⟨rfl, rfl, rfl, by decide⟩
  have secondLive : LiveArray indexed 1 secondCell #[zero, boxed] 4 := ⟨rfl, rfl, rfl, by decide⟩
  have retain : RetainFits indexed boxed := by
    intro loc eq
    have same : loc = 0 := by
      change Value.object (.heap 0) = .object (.heap loc) at eq
      cases eq
      rfl
    subst loc
    exact ⟨_, rfl, rfl, by change 1 + 1 < UInt32.size; decide⟩
  refine ⟨final, .letBind (tailBytes := mixedBytes) (unifiedNatLiteral (n := 4) rfl) ?_⟩
  refine .letBind (tailBytes := mixedBytes) (unifiedNatLiteral (n := 0) rfl) ?_
  refine .letBind (tailBytes := residentArrayAllocationBytes 4 + constructorAllocationBytes someInfo)
    (.box (middle := before) (value := boxed) rfl rfl rfl) ?_
  refine .letBind (tailBytes := constructorAllocationBytes someInfo)
    (.arrayExternal (target := emptyDecl) (op := .emptyWithCapacity) rfl (by cbv) rfl rfl rfl
      (.empty (.tagged 4))) ?_
  refine .letBind (tailBytes := constructorAllocationBytes someInfo)
    (.arrayExternal (target := pushDecl) (op := .push) rfl (by cbv) rfl rfl rfl
      (.push (item := zero) emptyLive rfl rfl (by decide) rfl)) ?_
  refine .letBind (tailBytes := constructorAllocationBytes someInfo)
    (.arrayExternal (target := sizeDecl) (op := .size) rfl (by cbv) rfl rfl rfl (.size firstLive)) ?_
  refine .letBind (tailBytes := constructorAllocationBytes someInfo)
    (.arrayExternal (target := pushDecl) (op := .push) rfl (by cbv) rfl rfl rfl
      (.push (item := boxed) sizedLive rfl rfl (by decide) rfl)) ?_
  refine .letBind (tailBytes := constructorAllocationBytes someInfo)
    (.natExternal (target := natImport ``Nat.add tobject) (op := .add) rfl (by cbv) rfl rfl rfl
      (.tagged 1) (.tagged 0)) ?_
  refine .letBind (tailBytes := constructorAllocationBytes someInfo)
    (.arrayExternal (target := getDecl) (op := .get!Internal) rfl (by cbv) rfl rfl rfl
      (.get (fallback := zero) secondLive (.tagged 1) retain rfl)) ?_
  refine .inc (middle := incremented) rfl rfl ?_ (.dec (middle := released) rfl rfl ?_)
  · intro loc cell eq found
    have same : loc = 0 := by
      change Value.object (.heap 0) = .object (.heap loc) at eq
      cases eq
      rfl
    subst loc
    have expected : findCell? read.heap 0 = some
        { semanticBoxCell (.uint64 x) with rc := 2 } := rfl
    change findCell? read.heap 0 = some cell at found
    rw [expected] at found
    cases found
    change 2 + 1 < UInt32.size
    decide
  · refine .letBind (tailBytes := 0)
      (.ctor (info := someInfo) (middle := final) (value := .object (.heap 2)) rfl (by cbv) rfl) ?_
    refine .letBind (tailBytes := 0) (.proj (value := boxed) rfl rfl rfl) ?_
    refine .letBind (tailBytes := 0) (.unbox (value := .scalar (.uint64 x)) rfl rfl rfl ?_) ?_
    · intro kind type
      have same : kind = .uint64 := by
        cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! type) (by decide +kernel)
      subst kind
      exact .heap _ (.uint64 x) rfl rfl rfl rfl
    · exact mixedReturn (lookup_bind_self ..)

open private FirBlueprint.Targets.CoreFragment.emptyStore from FirBlueprint.Targets.CoreFragmentPreservation

private def mixedInitial : Wasm.Store Host :=
  { FirBlueprint.Targets.CoreFragment.emptyStore with
    host := { FirBlueprint.Targets.CoreFragment.emptyStore.host with externals := unifiedProvider } }

/-- Array size determines the index of the boxed UInt64. The checked retain
and release operate on the fetched heap object. An Option constructor and
projection feed the unbox, then a join returns the original 64-bit word. -/
theorem mixedArrayScalarJoinRC_allInputs :
    ∃ symbolic target hosts, Compiles mixedArrayScalarJoinRCProgram symbolic target hosts ∧
      ∀ x : UInt64, ∃ final,
        (∃ limit, ∀ fuel ≥ limit, runProgram fuel validationExternals mixedArrayScalarJoinRCProgram
          mixedArrayScalarJoinRCEntry #[.scalar (.uint64 x)] {} =
            .done (ReturnedObservation final (.scalar (.uint64 x)))) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule mixedArrayScalarJoinRCEntry.toString
          mixedInitial [.i64 x] (RefinedReturnPost final (.scalar (.uint64 x)) .uint64 []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := mixedDecl) (body := mixedBody)
      (paramKinds := #[.uint64]) (resultKind := .uint64)
      mixedArrayScalarJoinRC_unifiedProgram rfl rfl (by decide) (by cbv) rfl
  refine ⟨symbolic, target, hosts, ⟨lowered, validated, adapted, resolved⟩, ?_⟩
  intro x
  obtain ⟨final, trace⟩ := mixedExecution x
  have state : ExecutionState unifiedProvider {} mixedInitial (initialWitness #[] #[]) mixedBytes :=
    ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields],
      rfl, rfl, ⟨rfl, rfl⟩, by constructor <;> decide +kernel⟩
  exact ⟨final, agree (args := #[.scalar (.uint64 x)]) (physical := [.i64 x])
    state rfl (.cons (.word64 .uint64) .nil) trace⟩

/-- The original high-bit test word as a specialization. -/
theorem mixedArrayScalarJoinRC_unifiedEndToEnd :
    ∃ symbolic target hosts, Compiles mixedArrayScalarJoinRCProgram symbolic target hosts ∧
      ∃ final, ConcreteExportTerminatesWith hosts.env target.wasmModule mixedArrayScalarJoinRCEntry.toString
        mixedInitial [.i64 0xfedcba9876543210]
        (RefinedReturnPost final (.scalar (.uint64 0xfedcba9876543210)) .uint64 []) := by
  obtain ⟨symbolic, target, hosts, compiled, agree⟩ := mixedArrayScalarJoinRC_allInputs
  obtain ⟨final, _, returns⟩ := agree 0xfedcba9876543210
  exact ⟨symbolic, target, hosts, compiled, final, returns⟩

end Mixed

end FirBlueprint.Targets.UnifiedFragment.ArrayExtension
