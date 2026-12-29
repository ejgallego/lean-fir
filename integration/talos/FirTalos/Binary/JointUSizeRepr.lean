import FirTalos.Binary.JointStringSize
import FirTalos.Binary.LinkerFixedWidthNat
import FirTalos.Binary.LinkerStringPosRaw

/-!
# Unconditional Allocating `USize.repr` Entry for the Joint Table (`tableHostIn`)

Constructs a complete `HelperEntry tablePrimitives tableHostIn` for
**`USize.repr`** (`ResidentString.usizeReprFunction`) — with **zero** argument
conditions in `covers`, completing 100% of `usizeTable` in `scalarPrimitives`!

- **Exact allocation size & reuse-clean padding:** `ResidentString.usizeReprFunction`
  counts the exact ASCII decimal digit length (`1..10`), allocates `40` bytes
  (`0..99999999`) or `48` bytes (`100000000..4294967295`) via
  `ResidentString.allocateCapacityFunction`, zeros the full aligned payload
  region (`[32..40)` or `[32..48)`) before writing ASCII digits backward, and
  returns an `.object` via `ResidentString.retypeObjectFunction`.
- **Full `tableHostIn` refinement:** Covers free-list reuse (`storeView_alloc_reuse`),
  bump allocation (`storeView_alloc_bump`), and bounded/observing OOM traps
  (`setFrontierStore b g oomFrontierMark`) in lockstep with
  `allocateIn (allocateString · x.toNat.repr)`.
- **Joint Table Team Rule:** Exports `HelperEntry tablePrimitives tableHostIn`
  (`entry`) without adding any standalone per-family `MeetsContract` theorem.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.USizeRepr

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.FixedWidthNat
open FirTalos.Linking.Joint.StringRead
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerStringRead FirTalos.Binary.StringReadContract
open FirTalos.Binary.StringReadContractAll FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw (stringAllocateCapacity_runs stringAllocateCapacity_oom_runs
  stringRetypeObject_runs)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction oomFrontierMark)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Resident.Reuse (pagesFor takeExact_split bumped)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok linkModule_runs
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyStepsPlanned applyPersistentPlan isTailCallStep
  requiresMaterializedBodies helperTailCalls transform from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private calls_of_declCalls declCalls decodePhysicalLanes_singleton decodePhysicalLane_word32
  still_of_isStillList simpleFir_isHelper_and_free extName_isHelper_and_free name_toString_head_two
  string_selected_slots string_selected_has byteArray_selected_slots scalarBox_slots_id
  outsideOtherFamilies_of_check not_contains_of_not_mem
  from FirTalos.Binary.LinkerStringRead
open private hasExtImport_of_runtime_filter hasExtImport_of_decl_filter
  hasExtImport_of_contains_filter not_contains_of_filter_subset
  runtimeOp_keeps_import runtimeOpWithRewrites_keeps_import scalarBox_keeps_import
  Post.runtimeOpsUnchecked_of Post.mutBindings Post.cacheRewind_of Post.floatRt
  fixedWidthAvailable_keeps_import arraysTrustedAvailable_keeps_import
  byteArraysTrustedAvailable_keeps_import from FirTalos.Binary.JointStringRead
open private splitList allocateIn_cursor_of_spec externalFn_trap_exhausted_decomp
  leafHostIn_decomp replaceRuntime_applyExternal_eq hostedServices_observe_typedTarget_none
  from FirTalos.Binary.JointStringSize
open private implementationHelperNames from Fir.Wasm.Emit.ResidentString

private theorem terminatesWith_mono {α : Type} {env : Wasm.HostEnv α} {m : Wasm.Module}
    {idx : Nat} {st : Wasm.Store α} {args : List Wasm.Value}
    {P Q : Wasm.Store α → List Wasm.Value → Prop}
    (h : TerminatesWith env m idx st args P)
    (hImp : ∀ s vs, P s vs → Q s vs) :
    TerminatesWith env m idx st args Q := by
  obtain ⟨N, hRun⟩ := h
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEq, hP⟩ := hRun fuel hle
  exact ⟨vs, st', hEq, hImp st' vs hP⟩

private theorem mapError_ok {α β γ : Type} {f : α → β} {x : Except α γ} {y : γ}
    (h : x.mapError f = .ok y) : x = .ok y := by
  cases x <;> cases h; rfl

private theorem transform_ok {ε : Type} [Repr ε] {label : String}
    {link : FwModule → Except ε FwModule} {m out : FwModule}
    (h : transform label link m = .ok out) : link m = .ok out :=
  mapError_ok h

private theorem functionTerminal_eq_nil_of_ret (sm : FwModule) (f : FwFunction)
    (hLast : f.body.getLast? = some .ret) :
    FirTalos.functionTerminal sm f = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  cases Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body with
  | error _ => rfl
  | ok flow =>
    cases hf : flow.fallthrough with
    | some _ => simp [hf]
    | none => simp [hf, hLast]

private theorem function_eq_of_same_ret {sm : FwModule} {f actual : FwFunction}
    (same : Same f actual) (hLast : f.body.getLast? = some .ret) :
    FirTalos.function sm actual = FirTalos.function sm f := by
  unfold FirTalos.function
  have hBody : FirTalos.instructions sm actual [] actual.body =
      FirTalos.instructions sm f [] f.body := by
    rw [same.body, FirTalos.Linking.adapted_same same f.body []]
  have hTermA : FirTalos.functionTerminal sm actual = [] :=
    functionTerminal_eq_nil_of_ret sm actual (by rw [same.body]; exact hLast)
  have hTermF : FirTalos.functionTerminal sm f = [] :=
    functionTerminal_eq_nil_of_ret sm f hLast
  have hLocs : actual.locals.toList.map (fun entry => FirTalos.abiKind entry.snd) =
      f.locals.toList.map (fun entry => FirTalos.abiKind entry.snd) := by
    have h := congrArg (List.map fun x : FVarId × Fir.Wasm.ValueType => FirTalos.valueType x.2)
      same.locals
    simpa [FirTalos.Linker.slots, Function.comp_def, FirTalos.abiKind] using h
  rw [hBody, hTermA, hTermF, same.params, same.results, hLocs]

private theorem checked_scalar_usize {v w : Spec.Value .bits32}
    (hChk : Spec.checkedValue v (.scalar .usize) = .ok w) :
    ∃ x : BitVec 32, v = .scalar (.usize x) := by
  have hM : v.matchesType (.scalar .usize) = true := by
    have hNE : (ImpureType.scalar ScalarType.usize == ImpureType.erased) = false := rfl
    have hNV : (ImpureType.scalar ScalarType.usize == ImpureType.void) = false := rfl
    unfold Spec.checkedValue at hChk
    simp only [hNE, hNV, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hChk
    unfold Spec.ensure at hChk
    cases hm : v.matchesType (.scalar .usize) with
    | true => rfl
    | false => simp [hm, Except.bind, bind] at hChk
  cases v with
  | scalar sv =>
    cases sv with
    | usize x => exact ⟨x, rfl⟩
    | _ => simp [Spec.Value.matchesType, Spec.ScalarValue.type] at hM; exact absurd hM (by decide)
  | object o =>
    cases o <;> (simp [Spec.Value.matchesType] at hM; exact absurd hM (by decide))
  | erased => exact absurd hM (by decide)

/-! ## Section 1: Ownership, signature typing, and `Served tablePrimitives tableHostIn` -/

/-- Ownership predicate for `USize.repr`. -/
def USizeReprOwn (n : Name) : Prop := n = ``USize.repr

/-- Helper functions installed by `.stringOperationsAvailable` for `USize.repr`. -/
def usizeReprHelpers : List FwFunction := [
  ResidentString.usizeReprFunction,
  ResidentString.allocateCapacityFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.retypeObjectFunction]

/-- Signature-only typing predicate for `USize.repr` (zero argument conditions). -/
def USizeReprTyped (m : Spec.Module) (n : Name) : Prop :=
  USizeReprOwn n ∧
  ∃ d attr p0,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0] ∧
    ImpureType.ofExpr? p0.type = some (.scalar .usize) ∧
    ImpureType.ofExpr? d.type = some .object

private theorem usizeRepr_not_arrayRead : isArrayRead ``USize.repr = false := rfl

private theorem ordinaryExternalImport_of_object {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact} {before : FwModule}
    {n : Name} {d : Spec.Decl} {attr : ExternAttrData} {l : Nat}
    (prog : ProgramFacts mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (warm : WarmImports art hosted before)
    (found : mod.program.findDecl? n = some d)
    (ext : d.value = .extern attr)
    (notPanic : Spec.isPanicCore n attr = false)
    (hRet : ImpureType.ofExpr? d.type = some .object) :
    OrdinaryExternalImport hosted l n := by
  have hImp : ∀ s, hosted.symbolic.imports[l]? = some s → s.key = .external n →
      s.signature.results.size = 1 ∧
      (∀ ts, s.externalTypes? = some ts → ts.isPanicCore = false) := by
    intro s hAt hKey
    have hMem : s ∈ art.source.imports := by
      rw [← warm.same]; exact Array.mem_of_getElem? hAt
    obtain ⟨d', attr', found', ext', emitted⟩ :=
      sourceExternal_of_key prog.accepted compiled hMem hKey
    have hd : d' = d := Option.some.inj (found'.symm.trans found)
    subst d'
    have ha : attr' = attr := by injection ext'.symm.trans ext
    subst attr'
    have dName : d.name = n := by
      simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
    let types : ExternalTypes := { params := d.params.map (·.type), result := d.type }
    cases sigRes : types.signature with
    | error _ => simp [Fir.Wasm.externalImport, types, sigRes] at emitted
    | ok sig =>
      let meta_ : ExternalTypes := { types with isPanicCore := Spec.isPanicCore d.name attr }
      let expected : Fir.Wasm.Import := {
        key := .external d.name
        moduleName := "lean.extern"
        itemName := Fir.Wasm.Symbol.spelling d.name
        signature := sig
        externalTypes? := some meta_ }
      have hEq : expected = s := by
        simpa [expected, meta_, Fir.Wasm.externalImport, types, sigRes, ext] using emitted
      have hSigEq : sig = s.signature := congrArg (fun i : Fir.Wasm.Import => i.signature) hEq
      have hMetaEq : s.externalTypes? = some meta_ :=
        (congrArg (fun i : Fir.Wasm.Import => i.externalTypes?) hEq).symm
      have rowSig : (ExternalTypes.mk (d.params.toList.toArray.map (·.type)) d.type
          (Spec.isPanicCore d.name attr)).signature = .ok s.signature := by
        have h0 : types.signature = .ok s.signature := sigRes.trans (congrArg Except.ok hSigEq)
        simpa [ExternalTypes.signature, types, Array.toArray_toList] using h0
      obtain ⟨_, _, hResKinds⟩ := externalTypes_signature_params_list
        (ps := d.params.toList) (resExpr := d.type)
        (isPanic := Spec.isPanicCore d.name attr) (sig := s.signature) rowSig
      have hResSz : s.signature.results.size = 1 := by
        have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .object hRet
        have hArr : Fir.Wasm.resultKinds d.type = .ok #[.object] := by
          unfold Fir.Wasm.resultKinds
          rw [hAbi]; rfl
        have hEqR : s.signature.results = #[.object] := (Except.ok.inj (hArr.symm.trans hResKinds)).symm
        simp [hEqR]
      refine ⟨hResSz, fun ts hTs => ?_⟩
      cases Option.some.inj (hTs.symm.trans hMetaEq)
      simp only [meta_, dName]
      exact notPanic
  exact ⟨fun s hAt hKey => (hImp s hAt hKey).1, fun s ts hAt hKey hTs => (hImp s hAt hKey).2 ts hTs⟩

/-- Unconditional `tablePrimitives` totality for `USize.repr`. -/
theorem usizeRepr_total {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat)
    (t : USizeReprTyped m q.name) (wf : q.wellFormed m) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨hName, d, attr, p0, found, ext, _, hPs, hP0Ty, hRet⟩ := t
  rw [USizeReprOwn] at hName
  obtain ⟨_, d', found', _, params, result, _, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have owned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found, hName]
    rfl
  have res : q.result = .object := Option.some.inj (result.symm.trans hRet)
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  rw [params, hPs] at size each
  obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
    rcases eq : q.args with ⟨l⟩
    rw [eq] at size
    match l, size with
    | [v0], _ => exact ⟨v0, rfl⟩
  obtain ⟨ty, _, hTy, hChk⟩ := each (p0, v0) (by simp [hArgs])
  cases Option.some.inj (hP0Ty.symm.trans hTy)
  obtain ⟨x, hx⟩ := checked_scalar_usize hChk
  dsimp only at hx
  subst hx
  have hLent : allLent q.params q.args = true := by
    simp [allLent, params, hPs, hArgs, Spec.Value.loc?]
  have hTab : scalarTable ``USize.repr [.scalar (.usize x)] = some (.leaf (.string x.toNat.repr)) := by
    simp only [scalarTable, leafTable, natTable, intTable, byteTable, word32Table, word64Table,
      usizeTable, fn1, Bind.bind, Option.bind]
    rfl
  have hMatches : (build h (.leaf (.string x.toNat.repr))).2.matchesType .object = true := rfl
  refine ⟨(build h (.leaf (.string x.toNat.repr))).2, (build h (.leaf (.string x.toNat.repr))).1, ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, hName, usizeRepr_not_arrayRead,
    Bool.false_eq_true, ↓reduceIte]
  show leafMeaning (scalarTable q.name) q h w = _
  unfold leafMeaning
  rw [hLent, owned, hName]
  simp [contents, hArgs, content, hTab, answerable, isLeaf, res, hMatches,
    Bind.bind, Option.bind, pure,
    show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]

/-- Unconditional `Served tablePrimitives tableHostIn USizeReprTyped`. -/
theorem usizeRepr_served : Served tablePrimitives tableHostIn USizeReprTyped :=
  .released fun w p t wf _ _ _ => usizeRepr_total p w t wf

/-! ## Section 2: Helper invariants, linker placement (`HelperInstalled`), and kept dependencies -/

private theorem usizeReprName_facts :
    isHelper ResidentString.usizeReprFunction.name = true ∧
    Linker.Free ResidentString.usizeReprFunction.name :=
  extName_isHelper_and_free ``USize.repr 'U'
    (name_toString_head_two "USize" "repr" 'U' (by decide) (by decide) (by decide +kernel) (by decide))
    (by decide) (by decide) (by decide) (by decide)

private theorem allocateCapacityName_facts :
    isHelper ResidentString.allocateCapacityName = true ∧
    Linker.Free ResidentString.allocateCapacityName :=
  simpleFir_isHelper_and_free "fir_string_allocate_capacity" 's'
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem expectedAllocationName_facts :
    isHelper ResidentString.expectedAllocationName = true ∧
    Linker.Free ResidentString.expectedAllocationName :=
  simpleFir_isHelper_and_free "fir_string_expected_allocation" 's'
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem retypeObjectName_facts :
    isHelper ResidentString.retypeObjectName = true ∧
    Linker.Free ResidentString.retypeObjectName :=
  simpleFir_isHelper_and_free "fir_string_retype_object" 's'
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem oomTrapName_isHelper : isHelper ResidentAllocator.oomTrapName = true := by
  show isHelper `fir_heap_oom = true; decide +kernel

private theorem allocateName_isHelper : isHelper ResidentAllocator.allocateName = true :=
  FirTalos.Binary.CoreHelperStays.isHelper_allocateName

private theorem usizeRepr_invariants :
    ReadHelperInvariants ResidentString.usizeReprFunction := by
  have hf := usizeReprName_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : declCalls ResidentString.usizeReprFunction.body =
      [ResidentString.allocateCapacityName, ResidentString.retypeObjectName] := rfl
  rw [hL] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact allocateCapacityName_facts.1
  · exact retypeObjectName_facts.1

private theorem allocateCapacity_invariants :
    ReadHelperInvariants ResidentString.allocateCapacityFunction := by
  have hf := allocateCapacityName_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : declCalls ResidentString.allocateCapacityFunction.body =
      [ResidentAllocator.oomTrapName, ResidentString.expectedAllocationName,
        ResidentAllocator.allocateName] := rfl
  rw [hL] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact oomTrapName_isHelper
  · exact expectedAllocationName_facts.1
  · exact allocateName_isHelper

private theorem expectedAllocation_invariants :
    ReadHelperInvariants ResidentString.expectedAllocationFunction := by
  have hf := expectedAllocationName_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : declCalls ResidentString.expectedAllocationFunction.body = [] := rfl
  rw [hL] at hn; cases hn

private theorem retypeObject_invariants :
    ReadHelperInvariants ResidentString.retypeObjectFunction := by
  have hf := retypeObjectName_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hL : declCalls ResidentString.retypeObjectFunction.body = [] := rfl
  rw [hL] at hn; cases hn

private theorem usizeReprHelpers_invariants :
    ∀ f ∈ usizeReprHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [usizeReprHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact usizeRepr_invariants
  · exact allocateCapacity_invariants
  · exact expectedAllocation_invariants
  · exact retypeObject_invariants

section StringSelected

open private internalizeSelected from Fir.Wasm.Emit.ResidentString

/-- `ResidentString.internalizeSelected` succeeds only if `m` already contains
both `ResidentAllocator.allocateName` and `ResidentAllocator.oomTrapName`. -/
private theorem string_selected_requires_allocator {m out : FwModule} {ds : Array Name}
    (ok : internalizeSelected m ds false = .ok out) :
    (∃ g ∈ m.functions, g.name = ResidentAllocator.allocateName) ∧
    (∃ g ∈ m.functions, g.name = ResidentAllocator.oomTrapName) := by
  unfold internalizeSelected at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  cases hCond : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
      m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
  | false =>
    rw [hCond] at ok
    simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | true =>
    obtain ⟨hA, hO⟩ := Bool.and_eq_true_iff.mp hCond
    obtain ⟨ia, hLta, hAta⟩ := Array.any_eq_true.mp hA
    obtain ⟨io, hLto, hAto⟩ := Array.any_eq_true.mp hO
    exact ⟨⟨_, Array.getElem_mem hLta, eq_of_beq hAta⟩,
      ⟨_, Array.getElem_mem hLto, eq_of_beq hAto⟩⟩

/-- When `ds.contains ``USize.repr = true`, `ResidentString.internalizeSelected`
installs all 4 `usizeReprHelpers` as `Rooted` functions in `out`. -/
private theorem usizeRepr_selected_rooted {m out : FwModule} {ds : Array Name}
    (hTrack : ∀ g ∈ m.functions, ∃ g' ∈ out.functions, g'.name = g.name)
    (hC : ds.contains ``USize.repr = true)
    (hSel : internalizeSelected m ds false = .ok out) :
    ∀ f ∈ usizeReprHelpers, Rooted out.functions f := by
  have hMemDs : ``USize.repr ∈ ds := Array.mem_of_contains_eq_true hC
  have hInImpl : ResidentString.externalName ``USize.repr ∈ implementationHelperNames ds := by
    unfold implementationHelperNames
    dsimp only
    repeat' apply mem_if_addUnique_left
    exact Array.mem_map_of_mem hMemDs
  have hSelHas := string_selected_has hSel
  have hMemU : ResidentString.usizeReprFunction ∈ out.functions :=
    hSelHas.2 _ (by simp [ResidentString.externalFunctions])
      (Array.contains_iff_exists_mem_beq.mpr ⟨_, hInImpl, beq_self_eq_true _⟩)
  have hMemCap : ResidentString.allocateCapacityFunction ∈ out.functions :=
    hSelHas.1 _ (by simp [ResidentString.internalFunctions])
  have hMemExp : ResidentString.expectedAllocationFunction ∈ out.functions :=
    hSelHas.1 _ (by simp [ResidentString.internalFunctions])
  have hMemRetype : ResidentString.retypeObjectFunction ∈ out.functions :=
    hSelHas.1 _ (by simp [ResidentString.internalFunctions])
  obtain ⟨⟨gA, hMemGA, hNameGA⟩, ⟨gO, hMemGO, hNameGO⟩⟩ :=
    string_selected_requires_allocator hSel
  obtain ⟨gA', hMemGA', hNameGA'⟩ := hTrack gA hMemGA
  obtain ⟨gO', hMemGO', hNameGO'⟩ := hTrack gO hMemGO
  intro f hf
  have hInv := usizeReprHelpers_invariants f hf
  simp only [usizeReprHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · refine ⟨⟨_, hMemU, .refl _⟩, hInv.settled, ?_, hInv.helper, hInv.real⟩
    refine calls_of_declCalls _ (by decide +kernel) (fun nm hn => ?_)
    have hL : declCalls ResidentString.usizeReprFunction.body =
        [ResidentString.allocateCapacityName, ResidentString.retypeObjectName] := rfl
    rw [hL] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨_, hMemCap, rfl⟩
    · exact ⟨_, hMemRetype, rfl⟩
  · refine ⟨⟨_, hMemCap, .refl _⟩, hInv.settled, ?_, hInv.helper, hInv.real⟩
    refine calls_of_declCalls _ (by decide +kernel) (fun nm hn => ?_)
    have hL : declCalls ResidentString.allocateCapacityFunction.body =
        [ResidentAllocator.oomTrapName, ResidentString.expectedAllocationName,
          ResidentAllocator.allocateName] := rfl
    rw [hL] at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨gO', hMemGO', hNameGO'.trans hNameGO⟩
    · exact ⟨_, hMemExp, rfl⟩
    · exact ⟨gA', hMemGA', hNameGA'.trans hNameGA⟩
  · refine ⟨⟨_, hMemExp, .refl _⟩, hInv.settled, ?_, hInv.helper, hInv.real⟩
    refine calls_of_declCalls _ (by decide +kernel) (fun nm hn => ?_)
    have hL : declCalls ResidentString.expectedAllocationFunction.body = [] := rfl
    rw [hL] at hn; cases hn
  · refine ⟨⟨_, hMemRetype, .refl _⟩, hInv.settled, ?_, hInv.helper, hInv.real⟩
    refine calls_of_declCalls _ (by decide +kernel) (fun nm hn => ?_)
    have hL : declCalls ResidentString.retypeObjectFunction.body = [] := rfl
    rw [hL] at hn; cases hn

/-- Both `.stringOperations` and `.stringOperationsAvailable` either leave `USize.repr`
probe slots untouched or install `ResidentString.usizeReprFunction` (`Rooted`) and rewrite
`USize.repr` probe slots. -/
private theorem usizeRepr_selected_installs {m out : FwModule} {ds : Array Name}
    (hTrack : ∀ g ∈ m.functions, ∃ g' ∈ out.functions, g'.name = g.name)
    (hBox : ``USize.repr ∉ ResidentScalarBox.externalDeclarations.toList)
    (hSel : internalizeSelected m ds false = .ok out) :
    Slots ``USize.repr ``USize.repr m.functions out.functions ∨
    (Rooted out.functions ResidentString.usizeReprFunction ∧
      Slots ``USize.repr (ResidentString.externalName ``USize.repr) m.functions out.functions) := by
  have hSl := string_selected_slots hBox m ds out hSel
  dsimp only at hSl
  by_cases hC : ds.contains ``USize.repr = true
  · rw [ite_eq_left hC] at hSl
    exact .inr ⟨usizeRepr_selected_rooted hTrack hC hSel ResidentString.usizeReprFunction
      (by simp [usizeReprHelpers]), hSl⟩
  · rw [ite_eq_right hC] at hSl
    exact .inl hSl

/-- When `HasExtImport ``USize.repr m`, `.stringOperationsAvailable` installs all 4
`usizeReprHelpers` as `Rooted` functions in `out`. -/
private theorem stringOpAvailable_installs_usizeRepr {m out : FwModule}
    (hImp : HasExtImport ``USize.repr m)
    (ok : applyStep false .stringOperationsAvailable m = .ok out) :
    ∀ d ∈ usizeReprHelpers, Rooted out.functions d := by
  have hTrack := steps_track (W := fun _ => False) [.stringOperationsAvailable]
    (fun t ht => ⟨by rw [List.mem_singleton.mp ht]; rfl, fun _ h => h.elim⟩)
    m out (by rw [applySteps, ok]; rfl)
  have hInDecl : ``USize.repr ∈ ResidentString.availableExternalDeclarations := by decide +kernel
  obtain ⟨imp, hMem, hKey⟩ := hImp
  obtain ⟨idxImp, hLtImp, hAtImp⟩ := Array.mem_iff_getElem.mp hMem
  have hAny : m.imports.any (·.declaration? == some ``USize.repr) = true :=
    Array.any_eq_true.mpr ⟨idxImp, hLtImp, by rw [hAtImp]; simp [Fir.Wasm.Import.declaration?, hKey]⟩
  set ds := ResidentString.availableExternalDeclarations.filter
    (fun d => m.imports.any (·.declaration? == some d))
  have hInDs : ``USize.repr ∈ ds := Array.mem_filter.mpr ⟨hInDecl, hAny⟩
  have hDsNonEmpty : ds.isEmpty = false := by
    cases hE : ds.isEmpty with
    | false => rfl
    | true =>
      have hNil : ds = #[] := Array.isEmpty_iff.mp hE
      rw [hNil] at hInDs
      exact absurd hInDs (by simp)
  have hDsContains : ds.contains ``USize.repr = true :=
    Array.contains_iff_exists_mem_beq.mpr ⟨``USize.repr, hInDs, beq_self_eq_true _⟩
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  unfold ResidentString.internalizeAvailable at ok'
  dsimp only at ok'
  change (if ds.isEmpty = true then Except.ok m else internalizeSelected m ds false) =
    .ok out at ok'
  rw [hDsNonEmpty] at ok'
  simp only [Bool.false_eq_true, ↓reduceIte] at ok'
  exact usizeRepr_selected_rooted hTrack.names hDsContains ok'

end StringSelected

open private internalizeSelected checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentByteArray in
/-- Every non-cache, non-tail linker step either preserves `USize.repr` probe slots
or installs `ResidentString.usizeReprFunction` (`Rooted`) and rewrites `USize.repr` probe slots. -/
private theorem usizeRepr_step_installs {s : ResidentLinker.Step} {m out : FwModule}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (ok : applyStep false s m = .ok out) :
    Slots ``USize.repr ``USize.repr m.functions out.functions ∨
    (Rooted out.functions ResidentString.usizeReprFunction ∧
      Slots ``USize.repr (ResidentString.externalName ``USize.repr) m.functions out.functions) := by
  have hOut : OutsideOtherFamilies ``USize.repr :=
    outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
  have hNotBA : ``USize.repr ∉ ResidentByteArray.externalDeclarations.toList := by
    have hChk : !ResidentByteArray.externalDeclarations.contains ``USize.repr = true := by decide +kernel
    intro hm
    have hYes := Array.contains_iff_exists_mem_beq.mpr ⟨``USize.repr, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
    rw [hYes] at hChk; cases hChk
  by_cases hStr1 : s = .stringOperations
  · subst hStr1
    have hTrack := steps_track (W := fun _ => False) [.stringOperations]
      (fun t ht => ⟨by rw [List.mem_singleton.mp ht]; rfl, fun _ h => h.elim⟩)
      m out (by rw [applySteps, ok]; rfl)
    unfold applyStep at ok; dsimp only at ok
    have hOk := mapError_ok ok
    unfold ResidentString.internalize at hOk
    exact usizeRepr_selected_installs hTrack.names hOut.2.2.2.2.2.2.1 hOk
  by_cases hStr2 : s = .stringOperationsAvailable
  · subst hStr2
    have hTrack := steps_track (W := fun _ => False) [.stringOperationsAvailable]
      (fun t ht => ⟨by rw [List.mem_singleton.mp ht]; rfl, fun _ h => h.elim⟩)
      m out (by rw [applySteps, ok]; rfl)
    unfold applyStep at ok; dsimp only at ok
    have hOk := mapError_ok ok
    unfold ResidentString.internalizeAvailable at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk; exact .inl (Slots.refl _ _)
    · exact usizeRepr_selected_installs hTrack.names hOut.2.2.2.2.2.2.1 hOk
  by_cases hBA1 : s = .byteArraysAvailable
  · subst hBA1
    left
    unfold applyStep at ok; dsimp only at ok
    have hOk := mapError_ok ok
    unfold ResidentByteArray.internalizeAvailable at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk; exact Slots.refl _ _
    · set ds := ResidentByteArray.externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d))
      have hStep : ∃ mid, Slots ``USize.repr ``USize.repr m.functions mid.functions ∧
          internalizeSelected mid ds checkedCalls false = .ok out := by
        split at hOk
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok hOk
          cases hPure; exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok hOk
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      have hSl := byteArray_selected_slots (n := ``USize.repr) mid ds checkedCalls out hSelOk
      dsimp only at hSl
      have hNotIn : ds.contains ``USize.repr = false := by
        apply not_contains_of_not_mem
        intro hm
        exact hNotBA (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1)
      rw [hNotIn] at hSl
      exact hMidSlots.trans hSl
  by_cases hBA2 : s = .byteArraysTrustedAvailable
  · subst hBA2
    left
    unfold applyStep at ok; dsimp only at ok
    have hOk := mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk; exact Slots.refl _ _
    · set ds := ResidentByteArray.externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d))
      have hStep : ∃ mid, Slots ``USize.repr ``USize.repr m.functions mid.functions ∧
          internalizeSelected mid ds trustedCalls false = .ok out := by
        split at hOk
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok hOk
          cases hPure; exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok hOk
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      have hSl := byteArray_selected_slots (n := ``USize.repr) mid ds trustedCalls out hSelOk
      dsimp only at hSl
      have hNotIn : ds.contains ``USize.repr = false := by
        apply not_contains_of_not_mem
        intro hm
        exact hNotBA (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1)
      rw [hNotIn] at hSl
      exact hMidSlots.trans hSl
  exact .inl (other_step_slots_id hOut hNoCache hNoTail hStr1 hStr2 hBA1 hBA2 ok)

/-- Complete `HelperInstalled` proof for `USize.repr` across the full
`closedApplicationAvailablePolicy` linker pipeline. -/
def usizeReprInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ USizeReprOwn n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ USizeReprOwn n ∧
        p = [.call (.declaration ResidentString.usizeReprFunction.name)] ∧
        fs = [ResidentString.usizeReprFunction]) :=
  .of_steps (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ => .any) (fun _ => .any)
    (fun _ _ _ => ⟨trivial, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hOwn⟩ s nc light ss m out _ run
      rw [USizeReprOwn] at hOwn; subst hOwn
      rcases usizeRepr_step_installs nc light run with hId | ⟨hRoot, hSl⟩
      · refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩
      · refine ⟨_, .inr ⟨[ResidentString.usizeReprFunction], ⟨``USize.repr, rfl, rfl, rfl, rfl⟩,
          by simpa using hRoot, by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hSl i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (by
      rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl⟩ _ there
      exact there _ rfl)

section PreStringImport

open private validateInput validateOutput installClosureApplicationGlobals
  from Fir.Wasm.Emit.ResidentRuntime
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral

private theorem preStringCommon_keeps_import_usizeRepr
    {s : ResidentLinker.Step} (hMem : s ∈ ResidentLinker.commonSteps.toList)
    {m out : FwModule} (h : HasExtImport ``USize.repr m)
    (ok : applyStep false s m = .ok out) :
    HasExtImport ``USize.repr out := by
  have hNeTag : ``USize.repr ≠ ResidentRuntime.getObjTagNatDeclaration := by decide
  have hNeU32 : ``USize.repr ≠ `UInt32.decEq := by decide
  simp only [ResidentLinker.commonSteps, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- getTag
    unfold applyStep at ok; dsimp only at ok
    exact runtimeOpWithRewrites_keeps_import h (transform_ok ok)
  · -- isShared
    unfold applyStep at ok; dsimp only at ok
    exact runtimeOp_keeps_import h (transform_ok ok)
  · -- getObjTagNatAvailable
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentRuntime.internalizeGetObjTagNat m false) := by
      unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      post
      · exact h
      · exact hasExtImport_of_decl_filter h fun imp hKey => by
          simp [Fir.Wasm.Import.declaration?, hKey, hNeTag]
    exact hP out ok'
  · -- readProjections
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentRuntime.internalizeReadProjections m false) := by
      unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · -- allocator
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals exact h
    exact hP out ok'
  · -- closureProjections
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hG : ∀ (b : Bool) (g),
        (if b then installClosureApplicationGlobals m else (m, g)).1.imports = m.imports :=
      fun b _ => by cases b <;> rfl
    have hP : Post (HasExtImport ``USize.repr) (ResidentRuntime.internalizeClosureProjections m false) := by
      unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h (hG _ _) fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · -- closureMatches
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentRuntime.internalizeClosureMatches m false) := by
      unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      · exact h
      · exact h1
    exact hP out ok'
  · -- constructors
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentConstructor.internalizeConstructors m false) := by
      unfold ResidentConstructor.internalizeConstructors
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- immediateNaturals
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentLiteral.internalizeImmediateNaturals m false) := by
      unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- partialApplications
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentClosureAllocation.internalizePartialApplications m false) := by
      unfold ResidentClosureAllocation.internalizePartialApplications
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- setters
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentMutation.internalizeSetters m false) := by
      unfold ResidentMutation.internalizeSetters
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · -- increments
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentReferenceCount.internalizeIncrements m false) := by
      unfold ResidentReferenceCount.internalizeIncrements
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- releases
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hSpec : HasExtImport ``USize.repr (ResidentRelease.specializeCheckedDecrements m) :=
      hasExtImport_of_runtime_filter h _
    have hP : Post (HasExtImport ``USize.repr) (ResidentRelease.internalizeReleases m false) := by
      unfold ResidentRelease.internalizeReleases
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter hSpec _
    exact hP out ok'
  · -- tagSetters
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentMutation.internalizeTagSetters m false) := by
      unfold ResidentMutation.internalizeTagSetters
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · -- cacheSets
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentCache.internalizeCacheSets m false) := by
      unfold ResidentCache.internalizeCacheSets
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.pureBind ?_
        | refine Post.cacheRewind_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_ | split
      all_goals first | exact h | exact h1 | exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- scalarBoxesAvailable
    unfold applyStep at ok; dsimp only at ok
    exact scalarBox_keeps_import hNeU32 h (transform_ok ok)

private theorem preStringFamily_keeps_import_usizeRepr
    {s : ResidentLinker.Step} (hPre : PreStringFamilyStep s)
    {m out : FwModule} (h : HasExtImport ``USize.repr m)
    (ok : applyStep false s m = .ok out) :
    HasExtImport ``USize.repr out := by
  have hNeU32 : ``USize.repr ≠ `UInt32.decEq := by decide
  rcases hPre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- numericAvailable
    have hNot : ResidentNumeric.externalDeclarations.contains ``USize.repr = false := by decide +kernel
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentNumeric.internalizeAvailable m false) := by
      unfold ResidentNumeric.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
    exact hP out ok'
  · -- bigNumeric
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentBigNumeric.internalize m false) := by
      unfold ResidentBigNumeric.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      obtain ⟨imp, hMem, hKey⟩ := h
      exact ⟨imp, hMem, hKey⟩
    exact hP out ok'
  · -- natArithmeticAvailable
    have hNot : ResidentNatArithmetic.externalDeclarations.contains ``USize.repr = false := by decide +kernel
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentNatArithmetic.internalizeAvailable m false) := by
      unfold ResidentNatArithmetic.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | (obtain ⟨imp, hMem, hKey⟩ := h; exact ⟨imp, hMem, hKey⟩)
        | exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
    exact hP out ok'
  · -- fixedWidthAvailable
    have hNot : ResidentFixedWidth.externalDeclarations.contains ``USize.repr = false := by decide +kernel
    unfold applyStep at ok; dsimp only at ok
    exact fixedWidthAvailable_keeps_import hNot h (transform_ok ok)
  · -- floatAvailable
    have hNot : ResidentFloat.externalDeclarations.contains ``USize.repr = false := by decide +kernel
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.floatRt h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      all_goals first | exact h | exact hasExtImport_of_contains_filter h1 (not_contains_of_filter_subset hNot)
    exact hP out ok'
  · -- arraysTrustedAvailable
    have hNot : ResidentArray.availableExternalDeclarations.contains ``USize.repr = false := by decide +kernel
    unfold applyStep at ok; dsimp only at ok
    exact arraysTrustedAvailable_keeps_import hNot h (transform_ok ok)
  · -- byteArraysTrustedAvailable
    have hNot : ResidentByteArray.externalDeclarations.contains ``USize.repr = false := by decide +kernel
    unfold applyStep at ok; dsimp only at ok
    exact byteArraysTrustedAvailable_keeps_import hNeU32 hNot h (transform_ok ok)
  · -- natModAvailable
    have hNeMod : ``USize.repr ≠ ResidentNatMod.declaration := by decide
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentNatMod.internalizeAvailable m false) := by
      unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (exact hasExtImport_of_decl_filter h fun imp hKey => by
            simp [Fir.Wasm.Import.declaration?, hKey, hNeMod])
    exact hP out ok'
  · -- natShiftAvailable
    have hNeSr : ``USize.repr ≠ ResidentNatShift.declaration := by decide
    have hNeLog : ``USize.repr ≠ ResidentNatShift.log2Declaration := by decide
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentNatShift.internalizeAvailable m false) := by
      unfold ResidentNatShift.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (exact hasExtImport_of_decl_filter h fun imp hKey => by
            simp [Fir.Wasm.Import.declaration?, hKey, hNeSr, hNeLog])
    exact hP out ok'
  · -- platformAvailable
    have hNePlat : ``USize.repr ≠ ResidentPlatform.declaration := by decide
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentPlatform.internalizeAvailable m false) := by
      unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (exact hasExtImport_of_decl_filter h fun imp hKey => by
            simp [Fir.Wasm.Import.declaration?, hKey, hNePlat])
    exact hP out ok'
  · -- usizeAvailable
    have hNot : ResidentUSize.externalDeclarations.contains ``USize.repr = false := by decide +kernel
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``USize.repr) (ResidentUSize.internalizeAvailable m false) := by
      unfold ResidentUSize.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
    exact hP out ok'

private theorem preStringStep_keeps_import_usizeRepr
    {s : ResidentLinker.Step} (hPre : PreStringStep s)
    {m out : FwModule} (h : HasExtImport ``USize.repr m)
    (ok : applyStep false s m = .ok out) :
    HasExtImport ``USize.repr out :=
  hPre.elim (fun hC => preStringCommon_keeps_import_usizeRepr hC h ok)
    (fun hF => preStringFamily_keeps_import_usizeRepr hF h ok)

private theorem applyPersistentPlan_keeps_import_usizeRepr
    {xs : Array ResidentLinker.Step} {m out : FwModule}
    (_light : ∀ s ∈ xs, isTailCallStep s = false)
    (hPre : ∀ s ∈ xs, PreStringStep s)
    (hImp : HasExtImport ``USize.repr m)
    (ok : applyPersistentPlan xs m = .ok out) : HasExtImport ``USize.repr out := by
  have hSteps : ∀ (steps : List ResidentLinker.Step) {a b : FwModule},
      (∀ s ∈ steps, PreStringStep s) → HasExtImport ``USize.repr a →
      applySteps false steps a = .ok b → HasExtImport ``USize.repr b := by
    intro steps
    induction steps with
    | nil => intro a b _ h ok; rw [applySteps] at ok; cases ok; exact h
    | cons s tl ih =>
      intro a b hP h ok
      rw [applySteps] at ok
      obtain ⟨mid, h1, h2⟩ := bind_ok ok
      exact ih (fun t ht => hP t (List.mem_cons_of_mem s ht))
        (preStringStep_keeps_import_usizeRepr (hP s (by simp)) h h1) h2
  unfold applyPersistentPlan at ok
  split at ok
  · cases ok; exact hImp
  · split at ok
    · simp [throw, Except.bind, bind] at ok
    · dsimp only at ok
      obtain ⟨planned, okSteps, ok⟩ := bind_ok ok
      have hPlanned := hSteps xs.toList (fun s hs => hPre s (by simpa using hs))
        (a := probeModule m) hImp okSteps
      refine (show Post (HasExtImport ``USize.repr) _ from ?_) out ok
      post
      exact hasExtImport_of_runtime_filter hPlanned _

private theorem steps_usizeRepr_progress (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false) :
    ∀ {m out : FwModule},
      applySteps false steps m = .ok out →
      ∀ pre post, steps = pre ++ .stringOperationsAvailable :: post →
        (∀ s ∈ pre, PreStringStep s) → HasExtImport ``USize.repr m →
        ∀ d ∈ usizeReprHelpers, Rooted out.functions d := by
  induction steps with
  | nil =>
    intro m out ok pre _ hEq _ _
    cases pre <;> simp at hEq
  | cons s xs ih =>
    intro m out ok pre post hEq hPre hM
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have lightRest : ∀ t ∈ xs, isTailCallStep t = false := fun t ht => light t (List.mem_cons_of_mem s ht)
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hRootA := stringOpAvailable_installs_usizeRepr hM first
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
      exact fun d hd => (hRootA d hd).next track.stay track.names
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hA := preStringStep_keeps_import_usizeRepr (hPre s (by simp)) hM first
      exact ih lightRest rest pre' post rfl (fun t ht => hPre t (List.mem_cons_of_mem s ht)) hA

private theorem planned_usizeRepr_rooted (k : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) {m out : FwModule},
      (∀ s ∈ pending, isTailCallStep s = false) →
      applyStepsPlanned k steps pending m = .ok out →
      (∀ pre post, pending.toList ++ steps = pre ++ .stringOperationsAvailable :: post →
        (∀ s ∈ pre, PreStringStep s) → HasExtImport ``USize.repr m →
        ∀ d ∈ usizeReprHelpers, Rooted out.functions d) ∧
      ((∀ d ∈ usizeReprHelpers, Rooted m.functions d) →
        ∀ d ∈ usizeReprHelpers, Rooted out.functions d) := by
  have batchRoot : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      (∀ d ∈ usizeReprHelpers, Rooted a.functions d) →
      ∀ d ∈ usizeReprHelpers, Rooted b.functions d := by
    intro xs a b light ok hR d hd
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact hR d hd
    · exact plan_keeps_rooted r light (hR d hd)
  have batchInstall : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) →
      xs.toList = pre ++ .stringOperationsAvailable :: post →
      (∀ s ∈ pre, PreStringStep s) →
      applyPersistentPlan xs a = .ok b → HasExtImport ``USize.repr a →
      ∀ d ∈ usizeReprHelpers, Rooted b.functions d := by
    intro xs a b pre post light hEq hPre ok hImp d hd
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · have hRootP := steps_usizeRepr_progress xs.toList
        (fun s hs => light s (by simpa using hs)) r.steps pre post hEq hPre hImp d hd
      exact plan_rooted_of_probe_local r light hRootP
  induction steps with
  | nil =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    exact ⟨fun pre post hEq hPre hImp => batchInstall light (by simpa using hEq) hPre ok hImp,
      fun hR => batchRoot light ok hR⟩
  | cons s xs ih =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
      have hTailKeep : (∀ d ∈ usizeReprHelpers, Rooted a.functions d) →
          ∀ d ∈ usizeReprHelpers, Rooted (helperTailCalls k a).functions d := fun hR d hd =>
        (tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k a).roots d (hR d hd)
      refine ⟨?_, fun hR => ihK (hTailKeep (batchRoot light first hR))⟩
      intro pre post hEq hPre hImp
      rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
      · exact ihK (hTailKeep (batchInstall light hPend hPre first hImp))
      · cases pre2 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hTailEq
          obtain ⟨rfl, _⟩ := hTailEq; simp [isTailCallStep] at hTail
        | cons s0 pre2' =>
          simp only [List.cons_append, List.cons.injEq] at hTailEq
          obtain ⟨rfl, hXs⟩ := hTailEq
          have hPrePend : ∀ t ∈ pending, PreStringStep t := fun t ht =>
            hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
          have hImpA := applyPersistentPlan_keeps_import_usizeRepr light hPrePend hImp first
          exact ihI pre2' post (by simpa using hXs)
            (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem s ht))) hImpA
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have hCache : s = .cacheSets := by
        cases s <;> first | rfl |
          (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
          (simp only [isTailCallStep, not_true_eq_false] at plain)
      subst hCache
      obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
      have hCacheKeep : (∀ d ∈ usizeReprHelpers, Rooted a.functions d) →
          ∀ d ∈ usizeReprHelpers, Rooted b.functions d := by
        obtain ⟨_, st, _, _⟩ := cache_stage_marked (G := fun _ _ _ => False) (D := fun _ => False)
          (fun _ h => h.elim) second k
        exact fun hR d hd => st.roots d (hR d hd)
      refine ⟨?_, fun hR => ihK (hCacheKeep (batchRoot light first hR))⟩
      intro pre post hEq hPre hImp
      rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
      · exact ihK (hCacheKeep (batchInstall light hPend hPre first hImp))
      · cases pre2 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hTailEq; cases hTailEq.1
        | cons s0 pre2' =>
          simp only [List.cons_append, List.cons.injEq] at hTailEq
          obtain ⟨rfl, hXs⟩ := hTailEq
          have hPrePend : ∀ t ∈ pending, PreStringStep t := fun t ht =>
            hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
          have hImpA := applyPersistentPlan_keeps_import_usizeRepr light hPrePend hImp first
          have hImpB := preStringCommon_keeps_import_usizeRepr
            (by simp [ResidentLinker.commonSteps]) hImpA second
          exact ihI pre2' post (by simpa using hXs)
            (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem .cacheSets ht))) hImpB
    · have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
        simp [List.append_assoc]
      have lightPush : ∀ t ∈ pending.push s, isTailCallStep t = false := by
        intro t ht
        rcases Array.mem_push.mp ht with ht | rfl
        · exact light t ht
        · simpa using plain
      obtain ⟨ihI, ihK⟩ := ih (pending.push s) lightPush ok
      exact ⟨fun pre post hEq hPre hImp => ihI pre post (hPush.trans hEq) hPre hImp, ihK⟩

/-- **Compiled dependency shipping for `USize.repr`:** every helper in
`usizeReprHelpers` (`usizeReprFunction`, `allocateCapacityFunction`,
`expectedAllocationFunction`, `retypeObjectFunction`) is shipped intact (`Kept`)
in `art.linked.functions`. -/
theorem compiled_usizeRepr_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external ``USize.repr) :
    Kept art.linked.functions usizeReprHelpers := by
  have hImpPrep : HasExtImport ``USize.repr (prepare art.source) := by
    have hIdx := compiled_prepared_external_import_index compiled srcAt key
    unfold FirTalos.findImportTarget? at hIdx
    obtain ⟨hLt, hAt, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hIdx
    have hDeclEq : (prepare art.source).imports[l].declaration? = some ``USize.repr := eq_of_beq hAt
    have hKeyEq : (prepare art.source).imports[l].key = .external ``USize.repr := by
      cases hK : (prepare art.source).imports[l].key <;>
        simp [Fir.Wasm.Import.declaration?, hK] at hDeclEq
      rw [hDeclEq]
    exact ⟨(prepare art.source).imports[l], Array.getElem_mem hLt, hKeyEq⟩
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link compiled
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨p, d'⟩, hInst, link⟩ := bind_ok link
  dsimp only at link
  obtain ⟨lMod, hLink, link⟩ := bind_ok link
  obtain ⟨rMod, hRes, link⟩ := bind_ok link
  cases link
  have hLink' : ResidentLinker.linkModule { ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName) with
      publicExports := (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
        (entries.map Fir.Wasm.Symbol.binaryName)).publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok lMod := by
    revert hLink
    cases ResidentLinker.linkModule _ p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, hFront, hSteps, hEnding⟩ := linkModule_runs rfl hLink'
  have hNePanic : ``USize.repr ≠ ResidentPanicReport.panicFunction.name := by decide
  have hImpS : HasExtImport ``USize.repr s :=
    front_keeps_import (installFunctions_keeps_import hNePanic hImpPrep hInst) hFront
  have hSplitStr : (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
        [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
         .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
         .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable]) ++
      .stringOperationsAvailable ::
      [.hashAvailable, .nameAvailable, .stringLiterals, .fallbacksAvailable,
       .directSelfTailCallsAvailable] := by
    simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps,
      Array.toList_append, List.append_assoc]
  have hPreAll : ∀ st ∈ (ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
      [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
       .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
       .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable],
      PreStringStep st := by
    intro st hst
    rcases List.mem_append.mp hst with hC | hF
    · left
      unfold ResidentLinker.availableCommonSteps at hC
      exact Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [PreStringFamilyStep]
  have hPlanned := planned_usizeRepr_rooted s.functions.size _ #[] (by simp) hSteps
  have hRootStr : ∀ u ∈ usizeReprHelpers, Rooted x.functions u :=
    hPlanned.1 _ _ (by simpa using hSplitStr) hPreAll hImpS
  obtain ⟨ρ, moves, _⟩ := FirTalos.Linker.last_places hEnding
  intro u hu there
  have hRU := hRootStr u hu
  have hInv := usizeReprHelpers_invariants u hu
  obtain ⟨g, memG, sameG⟩ := hRU.here
  have back : ∃ h ∈ lMod.functions, h.name = u.name := by
    obtain ⟨g1, mem1, eq1⟩ := there
    obtain ⟨h1, memH1, eqH1⟩ := reserveRange_names hRes mem1
    rcases installBounds_names memH1 with bad | ⟨k1, memK1, eqK1⟩
    · exact absurd ((eq1.symm.trans eqH1.symm).trans bad) hInv.free.2.1
    · exact ⟨k1, memK1, eqK1.trans (eqH1.trans eq1)⟩
  obtain ⟨h1, memH1, eqH1⟩ := back
  have atL := moves g memG ⟨h1, memH1, eqH1.trans sameG.name.symm⟩
  have atOut := reserveRange_keeps hRes
    (installBounds_keeps _ _ atL (by show Linker.Free g.name; rw [sameG.name]; exact hInv.free))
    (by show g.name ≠ ResidentAllocator.rewindName; rw [sameG.name]; exact hInv.free.1)
  exact ⟨_, atOut, sameG.name, sameG.params, sameG.results, sameG.locals,
    by dsimp only; rw [sameG.body, hInv.still ρ]⟩

end PreStringImport

/-! ## Section 3: Allocation dispatch for `allocateString` on `Allocating` stores -/

/-- Reuse / bump / OOM allocation dispatch for `allocateString · value` over any
`Allocating` store relation, built directly on `LinkerLiteral.stringLiteral_objectWriteSpec`,
`storeView_alloc_reuse`, and `storeView_alloc_bump`. -/
private theorem string_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {value : String}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hShort : (stringUtf8Bytes value).length ≤ maxImmediatePayload)
    (hAllocSmall : align8 (headerBytes + (stringUtf8Bytes value).length) < UInt32.size) :
    let s := a.host.runtime.heap
    let bytes := align8 (headerBytes + (stringUtf8Bytes value).length)
    (∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit),
      allocateIn (allocateString · value) s.released s = .ok (s', rest, addr) ∧
      addr.value + bytes < UInt32.size ∧
      addr.value + bytes ≤ b1.mem.pages * wasmPageBytes ∧
      b.mem.pages ≤ b1.mem.pages ∧
      Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)]) ∧
      R (setHeap (clearFailure a) s' rest)
        { b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat addr.value) value }) ∨
    (ReleasedBlockIndex.takeExact s.released bytes = none ∧
      (UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))) ∧
      (∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n allocFnIdx b [.i32 (UInt32.ofNat bytes)] {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b) := by
  set s := a.host.runtime.heap
  set bytes := align8 (headerBytes + (stringUtf8Bytes value).length)
  have hLeast : headerBytes ≤ bytes := by simp only [bytes, align8]; omega
  have hAligned : bytes % 8 = 0 := by simp only [bytes, align8]; omega
  have sv := alloc.store rel
  have hStartLe := alloc.startLe rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase hStartLe
  have hSF := alloc.frontier rel
  have hSpec := stringLiteral_objectWriteSpec hShort hAllocSmall
  cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    left
    obtain ⟨place, linkVal, hPlace, _, _, _, _, _, hLists1, hRuns⟩ :=
      allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound hTake
    obtain ⟨s', hAllocIn, sv', hSF', hPage', hCur', hRestAbove, hZero', hReport'⟩ :=
      storeView_alloc_reuse hSpec sv alloc.startBase (alloc.releasedAbove rel) hSF
        (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
    obtain ⟨before, after, hRelEq, _, _, hBlkBytes⟩ := takeExact_split hTake
    have hBlkMem : blk ∈ s.released := by rw [hRelEq]; simp
    have hDeadBlk := sv.lists.dead blk hBlkMem
    have hLimBlk : blk.address.value + blk.bytes ≤ s.heapCursor := hDeadBlk.limit
    have hFitsCur : s.heapCursor < UInt32.size := sv.lists.fits
    obtain ⟨t, hRelT, hMirT⟩ := sv.memory
    have hCurInB : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
    let b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
    have hB1Pages : b1.mem.pages = b.mem.pages := rfl
    have hFront' : ({ s' with released := rest } : MemoryState).FrontierInvariant :=
      ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
    have hCap' : ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).mem.pages ≤
        ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).memoryCap n 0 := by
      simpa only [writeStringBytesWasm_pages, hB1Pages, Wasm.Store.memoryCap] using alloc.cap rel
    have hR' := alloc.keep rel sv' (by rw [hCur']; exact hStartLe) hRestAbove hFront' hPage'
      hZero' hCap' rfl rfl (fun _ _ => rfl) hReport'
    exact ⟨s', rest, blk.address, b1, hAllocIn, by omega, by rw [hB1Pages]; omega,
      Nat.le_of_eq hB1Pages.symm, hRuns, hR'⟩
  | none =>
    by_cases hOom : UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))
    · right
      have hTrap := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
        memory32 hTake hLeast hAligned hAllocSmall hOom
      have ⟨hFull, hView⟩ := alloc.oom rel
      exact ⟨hTake, hOom, hTrap, hFull, hView⟩
    · left
      have hFits : s.heapCursor + bytes < UInt32.size := by omega
      have hRoom : pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0 := by
        have hCapOld := alloc.cap rel; omega
      obtain ⟨_, _, hCapB1, hRuns⟩ :=
        allocBlock_storeView_bump sv hBase (alloc.cap rel) allocAdapted allocNotImport allocFound
          memory32 hTake hLeast hAligned hFits hRoom
      obtain ⟨s', hFrontLt, hAllocIn, sv', hSF', hPage', hCur', hZero', hReport'⟩ :=
        storeView_alloc_bump hSpec sv alloc.startBase hStartLe hSF (alloc.pageAlign rel)
          (alloc.zeroTail rel) hTake hFits
      let b1 := bumped b g (s.heapCursor + bytes)
      have hB1PagesGe : b.mem.pages ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_left ..
      have hPagesForGe : pagesFor (s.heapCursor + bytes) ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_right ..
      have hEndInB1 : s.heapCursor + bytes ≤ b1.mem.pages * wasmPageBytes := by
        have hP : s.heapCursor + bytes ≤ pagesFor (s.heapCursor + bytes) * wasmPageBytes := by
          unfold pagesFor wasmPageBytes; omega
        exact Nat.le_trans hP (Nat.mul_le_mul_right _ hPagesForGe)
      have hFront' : ({ s' with released := s.released } : MemoryState).FrontierInvariant :=
        ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
      have hCap' : ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).mem.pages ≤
          ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).memoryCap n 0 := by
        simpa only [writeStringBytesWasm_pages, Wasm.Store.memoryCap] using hCapB1
      obtain ⟨_, hGLen, hGOther⟩ :=
        bumped_globals_frame b g (s.heapCursor + bytes)
          (writeStringBytesWasm b1.mem (UInt32.ofNat s.heapCursor) value)
      have hR' := alloc.keep rel sv' (by rw [hCur']; omega) (alloc.releasedAbove rel) hFront' hPage'
        hZero' hCap' rfl hGLen hGOther hReport'
      exact ⟨s', s.released, ⟨s.heapCursor, hFrontLt⟩, b1, hAllocIn, hFits, hEndInB1,
        hB1PagesGe, hRuns, hR'⟩

/-! ## Section 4: Complete `Operates tableHostIn` for `USize.repr` -/

/-- Complete `Operates` proof for `USize.repr` over `tableHostIn` (covering
free-list reuse, bump allocation of exact 40B/48B strings, and bounded/observing OOM). -/
theorem usizeReprOperates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ USizeReprTyped m n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ USizeReprOwn n ∧
        p = [.call (.declaration ResidentString.usizeReprFunction.name)] ∧
        fs = [ResidentString.usizeReprFunction])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ nMod T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have key : row.key = .external nm := by
    have eq : targetOf art.source row = .declaration nm := eq
    unfold targetOf at eq
    split at eq
    · next k => cases eq; exact k
    · cases eq
  have teq : t = .declaration nm := eq
  rw [teq] at made
  obtain ⟨_, e, hOwn, call, rfl⟩ := made
  cases e
  rw [USizeReprOwn] at hOwn; subst hOwn
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨uIdx, rfl, idxU⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨kFn, adU, atIndex, memK, eqK, hAdaptU, hFuncU⟩ := decoded_func_of_callIndex site.bytes idxU
  obtain ⟨_, there, move⟩ := moved ResidentString.usizeReprFunction (by simp) ⟨kFn, memK, eqK⟩
  obtain ⟨_, atIndex', sameU⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move usizeRepr_invariants.still) idxU
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨_, decl, attr, p0, found, ext, notPanic, ps, hP0Ty, hRet⟩ := typed
  have hOrd := ordinaryExternalImport_of_object (l := l) site.program site.compiled site.imports
    found ext notPanic hRet
  have hResSz := hOrd.1 row orig key
  obtain ⟨rKind, hResEq⟩ : ∃ rKind, row.signature.results = #[rKind] := by
    cases hR : row.signature.results.toList with
    | nil =>
      have : row.signature.results.size = 0 := by simpa using congrArg List.length hR
      omega
    | cons rk tl =>
      cases tl with
      | nil => exact ⟨rk, Array.toList_inj.mp (by simpa using hR)⟩
      | cons _ _ =>
        have : row.signature.results.size ≥ 2 := by
          have := congrArg List.length hR; simp at this; omega
        omega
  obtain ⟨types, hTypes, _, hHostAt⟩ := resolveHostsIn_external_at site.resolved orig key hResEq
  let extOp : ExternalOperation := {
    name := ``USize.repr
    signature := row.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hIsOrd : extOp.isPanicCore = false := hOrd.2 row types orig key hTypes
  have hClosed : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmitted : FirTalos.ExecSteps.Emitted nMod := translated_emitted site.bytes
  have hMem32 : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hImpResLen : imp.results.length = 1 := by
    obtain ⟨srcImp', srcAt', _, _, hRes⟩ := FirTalos.Linking.import_of_adapted_at at_
    cases orig.symm.trans srcAt'
    simpa [hResEq] using hRes
  obtain ⟨impl, hEnvAt, hModeRet, hModeTrap⟩ := mode.row hHostAt
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocFound⟩ :=
    decoded_func_of_mem site.bytes site.frontier.allocator
  have hAllocNotImp : nMod.imports[allocIdx]? = none := by rw [hClosed]; rfl
  have hAllocFound' : nMod.funcs[allocIdx - nMod.imports.length]? = some allocFn := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact hAllocFound
  have hKept := compiled_usizeRepr_kept_deps site.compiled srcAt key
  obtain ⟨capIdx, hCapCall⟩ :=
    callIndex_of_same_contains (callee := ResidentString.allocateCapacityName) sameU hAdaptU (by decide)
  obtain ⟨retIdx, hRetCall⟩ :=
    callIndex_of_same_contains (callee := ResidentString.retypeObjectName) sameU hAdaptU (by decide)
  obtain ⟨acCap, adCap, sameCap, hAdaptCap, hFuncCap⟩ :=
    kept_func_at (f := ResidentString.allocateCapacityFunction) site.bytes hKept
      (by simp [usizeReprHelpers]) hCapCall
  obtain ⟨acRet, adRet, sameRet, hAdaptRet, hFuncRet⟩ :=
    kept_func_at (f := ResidentString.retypeObjectFunction) site.bytes hKept
      (by simp [usizeReprHelpers]) hRetCall
  obtain ⟨expIdx, hExpCall⟩ :=
    callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameCap hAdaptCap (by decide)
  obtain ⟨oomIdx, hOomCall⟩ :=
    callIndex_of_same_contains (callee := ResidentAllocator.oomTrapName) sameCap hAdaptCap (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) site.bytes hKept
      (by simp [usizeReprHelpers]) hExpCall
  have hAdaptU' : FirTalos.function art.linked ResidentString.usizeReprFunction = .ok adU := by
    rw [← function_eq_of_same_ret sameU rfl]; exact hAdaptU
  have hAdaptCap' : FirTalos.function art.linked ResidentString.allocateCapacityFunction = .ok adCap := by
    rw [← function_eq_of_same_ret sameCap rfl]; exact hAdaptCap
  have hAdaptExp' : FirTalos.function art.linked ResidentString.expectedAllocationFunction = .ok adExp := by
    rw [← function_eq_of_same_ret sameExp rfl]; exact hAdaptExp
  have hAdaptRet' : FirTalos.function art.linked ResidentString.retypeObjectFunction = .ok adRet := by
    rw [← function_eq_of_same_ret sameRet rfl]; exact hAdaptRet
  have hNotArr : isArrayRead ``USize.repr = false := rfl
  have extractUSize : ∀ {a : Store Host} {args : List Wasm.Value} {lanes : List LaneValue},
      decodePhysicalLanes 0 extOp.signature.params.toList args = .ok lanes →
      TypedCall mod tables ``USize.repr (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap →
      ∃ x : BitVec 32,
        args = [.i32 (UInt32.ofBitVec x)] ∧
        contentsAt a.host.runtime.heap decl.params (lanes.toArray.map ConcreteValue.ofLaneValue) =
          some [.scalar (.usize x)] := by
    intro a args lanes hDec hTC
    obtain ⟨qSpec, hSpec, am, hQName, hWf, _, hLiveQ, hMemRel, hVals⟩ := hTC
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases Option.some.inj (found.symm.trans hFindWf)
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveQ mem) hBind hVals
    obtain ⟨size, each⟩ := Spec.RC.bindParams_typed hBind
    rw [hParamsWf, ps] at size each
    obtain ⟨v0, hQArr⟩ : ∃ v0, qSpec.args = #[v0] := by
      rcases eq : qSpec.args with ⟨l⟩
      rw [eq] at size
      match l, size with
      | [v0], _ => exact ⟨v0, rfl⟩
    obtain ⟨ty, _, hTy, hChk⟩ := each (p0, v0) (by simp [hQArr])
    cases Option.some.inj (hP0Ty.symm.trans hTy)
    obtain ⟨x, hx⟩ := checked_scalar_usize hChk
    dsimp only at hx
    subst hx
    have hLanesLen : lanes.length = 1 := by
      have h := hVals.1; rw [hQArr] at h; simpa using h
    obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
      match lanes with
      | [l0] => exact ⟨l0, rfl⟩
      | [] | _ :: _ :: _ => simp at hLanesLen
    obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
    subst hArgsEq
    have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) (.scalar (.usize x)) := by
      have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
    have hL0 : l0 = .word32 ⟨x.toNat, by simpa [wordModulus] using x.isLt⟩ := by
      generalize hCv : ConcreteValue.ofLaneValue l0 = cv at hVal0
      cases hVal0 with
      | usize _ =>
        cases l0 with
        | word32 w =>
          simp only [ConcreteValue.ofLaneValue, ConcreteValue.word32.injEq] at hCv
          cases hCv; rfl
        | word64 _ | float32Bits _ | float64Bits _ => simp [ConcreteValue.ofLaneValue] at hCv
    subst hL0
    have hA0 : a0 = .i32 (UInt32.ofNat x.toNat) := decodePhysicalLane_word32 hDec0
    have hU32Eq : UInt32.ofNat x.toNat = UInt32.ofBitVec x := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' x.isLt, UInt32.toNat_ofBitVec]
    rw [hU32Eq] at hA0
    subst hA0
    have hContAt : contentsAt a.host.runtime.heap decl.params
        ([LaneValue.word32 ⟨x.toNat, by simpa [wordModulus] using x.isLt⟩].toArray.map ConcreteValue.ofLaneValue) =
        some [.scalar (.usize x)] := by
      have h1 := hSameArgs.1
      rw [hParamsWf] at h1
      rw [h1]
      simp [contents, hQArr, content]
    exact ⟨x, rfl, hContAt⟩
  refine operation_helper hClosed hEmitted hFuncU at_ hEnvAt ?_ ?_
  · -- Returns branch
    intro a a' b args vs tail rel ran
    obtain ⟨wrapped, resource⟩ := hModeRet rel ran
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, _, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hIsOrd wrapped
    have hTC : TypedCall mod tables ``USize.repr
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      by_contra hNot
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_right hNot] at hTgt
      cases hTgt
    have hHostOk : tableHostIn mod ``USize.repr
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
        .ok res mem' w' ev := by
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_left hTC] at hTgt
      exact hTgt
    obtain ⟨x, rfl, hContAt⟩ := extractUSize hDec hTC
    have hLeafOk : leafHostIn mod scalarTable ``USize.repr
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
        .ok res mem' w' ev := by
      simpa [tableHostIn, hNotArr] using hHostOk
    obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
      leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafOk; cases hLeafOk)
    cases Option.some.inj (found.symm.trans hFind1)
    rw [hContAt] at hCA1; cases hCA1
    have hCResEq : cRes = .leaf (.string x.toNat.repr) := by
      change (fn1 fun w : Word => w.toNat.repr) [.scalar (.usize x)] = some cRes at hTbl1
      simp only [fn1, fn1?, Leaf.read, Leaf.give, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
      exact hTbl1.symm
    rw [hCResEq] at hAns1
    rw [hAns1] at hLeafOk
    unfold answerIn Primitives.place at hLeafOk
    have hAllocLeafEq : (allocateLeaf · (.string x.toNat.repr)) = (allocateString · x.toNat.repr) := rfl
    rw [hAllocLeafEq] at hLeafOk
    cases hHostAlloc : allocateIn (allocateString · x.toNat.repr)
        a.host.runtime.heap.released a.host.runtime.heap with
    | error _ =>
      rw [hHostAlloc] at hLeafOk
      dsimp only at hLeafOk; split at hLeafOk <;> cases hLeafOk
    | ok triple =>
      obtain ⟨sHost, restHost, addrHost⟩ := triple
      rw [hHostAlloc] at hLeafOk
      simp only [TargetReply.ok.injEq] at hLeafOk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hLeafOk
      have hLenEq : (stringUtf8Bytes x.toNat.repr).length = decimalDigitCount x.toNat :=
        stringUtf8Bytes_natRepr_length x.toNat
      have hLe10 : decimalDigitCount x.toNat ≤ 10 := decimalDigitCount_le_10 x.isLt
      have hBytesSmall : (stringUtf8Bytes x.toNat.repr).length < UInt32.size := by
        rw [hLenEq]; have : UInt32.size = 4294967296 := rfl; omega
      have hShort : (stringUtf8Bytes x.toNat.repr).length ≤ maxImmediatePayload := by
        rw [hLenEq]; exact Nat.le_trans hLe10 (by decide)
      have hAllocExact := usizeRepr_exact_allocation_bytes x
      have hAllocSmall : align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) < UInt32.size := by
        rw [hAllocExact]; split <;> decide
      have hFitsCap : decimalDigitCount x.toNat ≤ UInt32.size - (headerBytes + target.heapAlignment) := by
        have : UInt32.size = 4294967296 := rfl
        have : headerBytes = 32 := rfl
        have : target.heapAlignment = 8 := rfl
        omega
      have hU32ToNat : (UInt32.ofBitVec x).toNat = x.toNat := UInt32.toNat_ofBitVec
      rcases string_allocBlock_dispatch store.allocating rel hAllocAdapt
          hAllocNotImp hAllocFound' hMem32 hShort hAllocSmall with
        ⟨s', rest, addrOut, b1, hAllocIn, hAddrFit, hAddrIn, hPagesGe, hAllocRun, hRel1⟩ |
        ⟨hTakeNone, hOomCond, hAllocOom, _, hViewEq⟩
      · -- Target allocated in lockstep (reuse or bump)
        rw [hAllocIn] at hHostAlloc
        cases hHostAlloc
        have hAddrNat : (UInt32.ofNat addrHost.value).toNat = addrHost.value :=
          UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addrHost.isLt)
        have hPagesPos : 0 < b1.mem.pages := by
          have hPos : 0 < addrHost.value + align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) := by
            rw [hAllocExact]; split <;> omega
          by_contra hZero
          have hP0 : b1.mem.pages = 0 := by omega
          rw [hP0, Nat.zero_mul] at hAddrIn
          omega
        have hCapRun : Wasm.TerminatesWith {} nMod capIdx b
            [.i32 (UInt32.ofNat (decimalDigitCount (UInt32.ofBitVec x).toNat)),
             .i32 (UInt32.ofNat (decimalDigitCount (UInt32.ofBitVec x).toNat))]
            (fun st' vs =>
              st' = { b1 with mem := (writeHeader32 b1.mem (UInt32.ofNat addrHost.value)
                ObjectKind.string.code stringUtf8Marker
                (UInt32.ofNat (decimalDigitCount (UInt32.ofBitVec x).toNat))
                (UInt32.ofNat (align8 (headerBytes + decimalDigitCount (UInt32.ofBitVec x).toNat)))) } ∧
              vs = [.i32 (UInt32.ofNat addrHost.value)]) := by
          rw [hU32ToNat]
          have hRun := stringAllocateCapacity_runs (tail := []) hClosed hOomCall hExpCall hAllocCall
            hAdaptCap' hFuncCap hAdaptExp' hFuncExp (le_refl _) hFitsCap
            (by simpa only [← hLenEq] using hAllocRun)
            (by
              rw [hAddrNat]
              have : headerBytes ≤ align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) := by
                unfold align8; omega
              omega)
          have hRun' : Wasm.TerminatesWith {} nMod capIdx b
              [.i32 (UInt32.ofNat (decimalDigitCount x.toNat)),
               .i32 (UInt32.ofNat (decimalDigitCount x.toNat))]
              (fun b' out =>
                b' = { b1 with mem := (FirTalos.Binary.LinkerStringPosRaw.writeHeader32Aux2
                  b1.mem (UInt32.ofNat addrHost.value) ObjectKind.string.code stringUtf8Marker
                  (UInt32.ofNat (decimalDigitCount x.toNat)) 0
                  (UInt32.ofNat (align8 (headerBytes + decimalDigitCount x.toNat)))) } ∧
                out = [.i32 (UInt32.ofNat addrHost.value)]) := by
            simpa only [List.append_nil] using hRun
          exact hRun'
        have hRetypeRun : ∀ bFinal : Store Unit, bFinal.mem.pages = b1.mem.pages →
            Wasm.TerminatesWith {} nMod retIdx bFinal [.i32 (UInt32.ofNat addrHost.value)]
              (fun st' vs => st' = bFinal ∧ vs = [.i32 (UInt32.ofNat addrHost.value)]) := by
          intro bFinal hP
          exact stringRetypeObject_runs (tail := []) hClosed hAdaptRet' hFuncRet (by omega)
        have hRuns := usizeRepr_runs (tail := tail) hCapCall hRetCall hAdaptU'
          (by rw [hClosed]; rfl) (by rw [hClosed, List.length_nil, Nat.sub_zero]; exact hFuncU)
          hCapRun
          (by rw [hAddrNat, hU32ToNat]; exact hAddrIn)
          (by rw [hAddrNat, hU32ToNat]; omega)
          hRetypeRun
        have hPostRel : R a' { b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat addrHost.value) x.toNat.repr } := by
          rw [hA', replaceRuntime_applyExternal_eq]
          refine store.silent hRel1 ?_
          exact hostedServices_observe_typedTarget_none hIsOrd hTgt
        refine .inl (terminatesWith_mono hRuns ?_)
        rintro final values ⟨rfl, rfl⟩
        rw [hU32ToNat]
        refine ⟨?_, hPostRel⟩
        simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
          List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
      · -- Target OOMed while host succeeded
        rcases resource with ⟨postCursor, cap⟩ | cutOom
        · exfalso
          have hSpecStr := stringLiteral_objectWriteSpec hShort hAllocSmall
          have hCurEq : sHost.heapCursor =
              a.host.runtime.heap.heapCursor + align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) :=
            allocateIn_cursor_of_spec hSpecStr (store.allocating.frontier rel)
              (by rw [hAllocExact]; split <;> decide) hTakeNone hHostAlloc
          have hPostCur : a.host.runtime.heap.heapCursor +
              align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) < UInt32.size := by
            rw [← hCurEq]
            simpa [hA', replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using postCursor
          rcases hOomCond with hTooWide | ⟨_, hTooPages⟩
          · omega
          · have hPB : pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length)) ≤ 65536 := by
              unfold pagesFor wasmPageBytes
              have : UInt32.size = 4294967296 := rfl; omega
            omega
        · right
          have hCapOom : ∃ N, ∀ fuel ≥ N,
              Wasm.run fuel nMod capIdx b
                [.i32 (UInt32.ofNat (decimalDigitCount (UInt32.ofBitVec x).toNat)),
                 .i32 (UInt32.ofNat (decimalDigitCount (UInt32.ofBitVec x).toNat))] {} =
                .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
            rw [hU32ToNat]
            have hO := stringAllocateCapacity_oom_runs (tail := []) hClosed hOomCall hExpCall hAllocCall
              hAdaptCap' hFuncCap hAdaptExp' hFuncExp (le_refl _) hFitsCap
              (by simpa only [← hLenEq] using hAllocOom)
            simpa only [List.append_nil] using hO
          obtain ⟨N, hN⟩ := usizeRepr_oom_runs (tail := tail) hClosed hCapCall hRetCall hAdaptU'
            hFuncU hCapOom
          exact ⟨N, setFrontierStore b g oomFrontierMark, "unreachable",
            hN N (Nat.le_refl _), cutOom, hViewEq⟩
  · -- Traps branch
    intro a a' b args tail msg rel trapped ended
    obtain ⟨wrapped, cutOom⟩ := hModeTrap rel trapped ended
    obtain ⟨lanes, eEx, hDec, hTgt⟩ :=
      externalFn_trap_exhausted_decomp (store.pinned rel) hIsOrd wrapped (store.exhausted a' ended)
    have hTC : TypedCall mod tables ``USize.repr
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      by_contra hNot
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_right hNot] at hTgt
      cases hTgt
    have hLeafEx : leafHostIn mod scalarTable ``USize.repr
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
        .exhausted eEx := by
      dsimp only [extOp] at hTgt
      rw [typedTarget, ite_eq_left hTC] at hTgt
      simpa [tableHostIn, hNotArr] using hTgt
    obtain ⟨x, rfl, hContAt⟩ := extractUSize hDec hTC
    obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
      leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafEx; cases hLeafEx)
    cases Option.some.inj (found.symm.trans hFind1)
    rw [hContAt] at hCA1; cases hCA1
    have hCResEq : cRes = .leaf (.string x.toNat.repr) := by
      change (fn1 fun w : Word => w.toNat.repr) [.scalar (.usize x)] = some cRes at hTbl1
      simp only [fn1, fn1?, Leaf.read, Leaf.give, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
      exact hTbl1.symm
    rw [hCResEq] at hAns1
    rw [hAns1] at hLeafEx
    unfold answerIn Primitives.place at hLeafEx
    have hAllocLeafEq : (allocateLeaf · (.string x.toNat.repr)) = (allocateString · x.toNat.repr) := rfl
    rw [hAllocLeafEq] at hLeafEx
    have hHostErr : ∃ err, allocateIn (allocateString · x.toNat.repr)
        a.host.runtime.heap.released a.host.runtime.heap = .error err := by
      cases hA : allocateIn (allocateString · x.toNat.repr)
          a.host.runtime.heap.released a.host.runtime.heap with
      | ok _ => rw [hA] at hLeafEx; cases hLeafEx
      | error err => exact ⟨err, rfl⟩
    have hLenEq : (stringUtf8Bytes x.toNat.repr).length = decimalDigitCount x.toNat :=
      stringUtf8Bytes_natRepr_length x.toNat
    have hLe10 : decimalDigitCount x.toNat ≤ 10 := decimalDigitCount_le_10 x.isLt
    have hBytesSmall : (stringUtf8Bytes x.toNat.repr).length < UInt32.size := by
      rw [hLenEq]; have : UInt32.size = 4294967296 := rfl; omega
    have hShort : (stringUtf8Bytes x.toNat.repr).length ≤ maxImmediatePayload := by
      rw [hLenEq]; exact Nat.le_trans hLe10 (by decide)
    have hAllocExact := usizeRepr_exact_allocation_bytes x
    have hAllocSmall : align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) < UInt32.size := by
      rw [hAllocExact]; split <;> decide
    have hFitsCap : decimalDigitCount x.toNat ≤ UInt32.size - (headerBytes + target.heapAlignment) := by
      have : UInt32.size = 4294967296 := rfl
      have : headerBytes = 32 := rfl
      have : target.heapAlignment = 8 := rfl
      omega
    have hU32ToNat : (UInt32.ofBitVec x).toNat = x.toNat := UInt32.toNat_ofBitVec
    rcases string_allocBlock_dispatch store.allocating rel hAllocAdapt
        hAllocNotImp hAllocFound' hMem32 hShort hAllocSmall with
      ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hAllocOom, _, hViewEq⟩
    · obtain ⟨err, hErr⟩ := hHostErr
      rw [hAllocIn] at hErr; cases hErr
    · have hCapOom : ∃ N, ∀ fuel ≥ N,
          Wasm.run fuel nMod capIdx b
            [.i32 (UInt32.ofNat (decimalDigitCount (UInt32.ofBitVec x).toNat)),
             .i32 (UInt32.ofNat (decimalDigitCount (UInt32.ofBitVec x).toNat))] {} =
            .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
        rw [hU32ToNat]
        have hO := stringAllocateCapacity_oom_runs (tail := []) hClosed hOomCall hExpCall hAllocCall
          hAdaptCap' hFuncCap hAdaptExp' hFuncExp (le_refl _) hFitsCap
          (by simpa only [← hLenEq] using hAllocOom)
        simpa only [List.append_nil] using hO
      obtain ⟨N, hN⟩ := usizeRepr_oom_runs (tail := tail) hClosed hCapCall hRetCall hAdaptU'
        hFuncU hCapOom
      exact ⟨N, setFrontierStore b g oomFrontierMark, "unreachable",
        hN N (Nat.le_refl _), cutOom, hViewEq⟩

/-! ## Section 5: Complete `HelperEntry tablePrimitives tableHostIn` -/

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn`** for `USize.repr`
(zero argument conditions in `covers`, covering exact 40B/48B reuse/bump allocation
and bounded/observing OOM, completing 100% of `usizeTable`!). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ USizeReprTyped m n
  owns t := ∃ n, t = .declaration n ∧ USizeReprOwn n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.1⟩
  make _ t p fs := ∃ n, t = .declaration n ∧ USizeReprOwn n ∧
    p = [.call (.declaration ResidentString.usizeReprFunction.name)] ∧
    fs = [ResidentString.usizeReprFunction]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro _ _ ⟨_, eq, h, _⟩ ⟨s, hs⟩; cases eq; rw [h] at hs; cases hs
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact usizeRepr_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro _ _ _ _ _ _ _ w prog ⟨_, eq, t⟩; cases eq; exact usizeRepr_served.total w prog t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ prog ⟨_, eq, t⟩; cases eq; exact usizeRepr_served.related prog t }
  installed := usizeReprInstalled
  operates := usizeReprOperates

end FirTalos.Linking.Joint.USizeRepr
