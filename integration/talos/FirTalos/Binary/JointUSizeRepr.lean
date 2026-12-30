import FirTalos.Binary.JointStringSize
import FirTalos.Binary.LinkerFixedWidthNat
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.StringAllocDispatch
import FirTalos.Binary.StringAllocateExact

/-!
# Decimal strings for `USize.repr`

The joint table entry covers every 32-bit input. The decimal string has
one to ten digits, so the allocator requests 40 bytes through 99,999,999
and 48 bytes thereafter. It sets the header and clears the padding on
both fresh and reused blocks. The writer fills the entire payload in
reverse order before returning the retyped pointer.

The allocation proof also accounts for the marked exhaustion trap under
the bounded and observing contracts.
-/

set_option autoImplicit false

namespace FirTalos.Linking.FixedWidthNat

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete

/-- Writing all decimal digits overwrites the reused payload. The allocator
has already cleared precisely the bytes after the last digit. -/
theorem usizeRepr_mem_eq_writeStringBytesWasm (mem : Wasm.Mem) {addr : UInt32} (x : UInt32)
    (fit : addr.toNat + align8 (headerBytes + (stringUtf8Bytes x.toNat.repr).length) ≤ UInt32.size) :
    writeDecimalBack (stringBlock mem addr (decimalDigitCount x.toNat)) addr
        (decimalDigitCount x.toNat) x.toNat =
      writeStringBytesWasm mem addr x.toNat.repr := by
  have len := stringUtf8Bytes_natRepr_length x.toNat
  have small := decimalDigitCount_le_10 x.toBitVec.isLt
  have payload : addr.toNat + headerBytes + decimalDigitCount x.toNat ≤ UInt32.size := by
    rw [len] at fit
    unfold align8 at fit
    omega
  rw [writeDecimalBack_eq_writeBytesWasm _ payload, decimalBytes_eq_stringUtf8Bytes]
  simpa only [len] using stringBlock_write mem addr x.toNat.repr (by rw [len]; exact small.trans (by decide)) fit

end FirTalos.Linking.FixedWidthNat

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
open FirTalos.Binary.LinkerStringPosRaw (stringAllocateCapacity_oom_runs
  stringRetypeObject_runs)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction oomFrontierMark)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Resident.Reuse (pagesFor)
open FirTalos.Linker (bind_ok)

open private applyStep applySteps isTailCallStep transform from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private calls_of_declCalls declCalls decodePhysicalLanes_singleton decodePhysicalLane_word32
  still_of_isStillList simpleFir_isHelper_and_free extName_isHelper_and_free name_toString_head_two
  string_selected_slots string_selected_has byteArray_selected_slots scalarBox_slots_id
  outsideOtherFamilies_of_check not_contains_of_not_mem
  from FirTalos.Binary.LinkerStringRead
open private allocateIn_cursor_of_spec externalFn_trap_exhausted_decomp
  leafHostIn_decomp replaceRuntime_applyExternal_eq hostedServices_observe_typedTarget_none
  from FirTalos.Binary.JointStringSize
open private implementationHelperNames from Fir.Wasm.Emit.ResidentString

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

/-- The compiled string step retains the formatter and its allocation helpers. -/
theorem compiled_usizeRepr_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external ``USize.repr) :
    Kept art.linked.functions usizeReprHelpers := by
  exact compiled_stringGroup_kept compiled srcAt key
    (by unfold OutsidePreString OutsideCommon OutsideNumeric; decide +kernel)
    (by decide) stringOpAvailable_installs_usizeRepr usizeReprHelpers_invariants

/-! ## Section 3: Complete `Operates tableHostIn` for `USize.repr` -/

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
      have hShort : (stringUtf8Bytes x.toNat.repr).length ≤ maxImmediatePayload := by
        rw [hLenEq]; exact Nat.le_trans hLe10 (by decide)
      have hAllocExact := usizeRepr_exact_allocation_bytes x
      have hU32ToNat : (UInt32.ofBitVec x).toNat = x.toNat := UInt32.toNat_ofBitVec
      rcases string_allocBlock_dispatch store.allocating rel hAllocAdapt
          hAllocNotImp hAllocFound' hMem32 hShort with
        ⟨s', rest, addrOut, b1, hAllocIn, hAddrFit, hAddrIn, _, aligned, _, hAllocRun, hRel1⟩ |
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
        have hCapRun := stringAllocateExact_runs (tail := []) (addr := addrHost)
          hClosed hOomCall hExpCall hAllocCall hAdaptCap' hFuncCap hAdaptExp' hFuncExp
          hShort hAddrFit hAddrIn aligned hAllocRun
        rw [hLenEq, ← hU32ToNat] at hCapRun
        have hRetypeRun : ∀ bFinal : Store Unit, bFinal.mem.pages =
            (stringBlock b1.mem (UInt32.ofNat addrHost.value)
              (decimalDigitCount (UInt32.ofBitVec x).toNat)).pages →
            Wasm.TerminatesWith {} nMod retIdx bFinal [.i32 (UInt32.ofNat addrHost.value)]
              (fun st' vs => st' = bFinal ∧ vs = [.i32 (UInt32.ofNat addrHost.value)]) := by
          intro bFinal hP
          rw [stringBlock_pages] at hP
          exact stringRetypeObject_runs (tail := []) hClosed hAdaptRet' hFuncRet (by omega)
        have hRuns := usizeRepr_runs (tail := tail) hCapCall hRetCall hAdaptU'
          (by rw [hClosed]; rfl) (by rw [hClosed, List.length_nil, Nat.sub_zero]; exact hFuncU)
          hCapRun
          (by rw [hAddrNat, hU32ToNat, stringBlock_pages]; exact hAddrIn)
          (by rw [hAddrNat, hU32ToNat]; omega)
          hRetypeRun
        have hPostRel : R a' { b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat addrHost.value) x.toNat.repr } := by
          rw [hA', replaceRuntime_applyExternal_eq]
          refine store.silent hRel1 ?_
          exact hostedServices_observe_typedTarget_none hIsOrd hTgt
        refine .inl (FirTalos.Concrete.ResidentNat.terminatesWith_conseq hRuns ?_)
        rintro final values ⟨rfl, rfl⟩
        have canonical := usizeRepr_mem_eq_writeStringBytesWasm b1.mem
          (addr := UInt32.ofNat addrHost.value) (UInt32.ofBitVec x)
          (by rw [hAddrNat, hU32ToNat]; exact hAddrFit.le)
        rw [hU32ToNat] at canonical
        simp only [hU32ToNat, canonical]
        refine ⟨?_, hPostRel⟩
        simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
          List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
      · -- Target OOMed while host succeeded
        rcases resource with ⟨postCursor, cap⟩ | cutOom
        · exfalso
          have hSpecStr := stringLiteral_objectWriteSpec hShort
            (FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hShort)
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
              hAdaptCap' hFuncCap hAdaptExp' hFuncExp (le_refl _) hShort hAllocOom
            simpa only [List.append_nil, hLenEq] using hO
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
    have hShort : (stringUtf8Bytes x.toNat.repr).length ≤ maxImmediatePayload := by
      rw [hLenEq]; exact Nat.le_trans hLe10 (by decide)
    have hU32ToNat : (UInt32.ofBitVec x).toNat = x.toNat := UInt32.toNat_ofBitVec
    rcases string_allocBlock_dispatch store.allocating rel hAllocAdapt
        hAllocNotImp hAllocFound' hMem32 hShort with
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
          hAdaptCap' hFuncCap hAdaptExp' hFuncExp (le_refl _) hShort hAllocOom
        simpa only [List.append_nil, hLenEq] using hO
      obtain ⟨N, hN⟩ := usizeRepr_oom_runs (tail := tail) hClosed hCapCall hRetCall hAdaptU'
        hFuncU hCapOom
      exact ⟨N, setFrontierStore b g oomFrontierMark, "unreachable",
        hN N (Nat.le_refl _), cutOom, hViewEq⟩

/-! ## Section 4: Complete `HelperEntry tablePrimitives tableHostIn` -/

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
