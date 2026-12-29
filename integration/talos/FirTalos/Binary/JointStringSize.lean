import FirTalos.Binary.JointStringRead
import FirTalos.Binary.JointReleased
import FirTalos.Binary.LinkerNatAddSubAlloc

/-!
# Unconditional Allocating `String` Size Entries for the Joint Table (`tableHostIn`)

Constructs a complete `HelperEntry tablePrimitives tableHostIn` for the two
allocating `Nat`-returning `String` size externals — with **zero** argument
conditions in `covers`:

1. **`String.utf8ByteSize`** (`ResidentString.utf8ByteSizeFunction`)
2. **`String.length`** (`ResidentString.publicLengthFunction` → `ResidentString.lengthFunction`)

Both declarations take one borrowed `String` (`p0.borrow = true`) and return
`.tobject` (`ImpureType.ofExpr? d.type = some .tobject`), so `tablePrimitives`
and `tableHostIn` serve **every** live `String` that fits in 32-bit linear memory
(`0 ≤ len < 2^32`):
- When `len ≤ maxImmediatePayload` (`< 2^31`): `ResidentNumeric.makeNaturalName`
  takes the immediate branch, leaves the store unchanged, and returns the tagged
  word `2 * len + 1`.
- When `maxImmediatePayload < len` (`2^31 ≤ len < 2^32`): `makeNaturalName` calls
  `ResidentNumeric.allocateOneLimbName` → `ResidentAllocator.allocateName 40`,
  reusing an exact 40-byte released block or bumping the frontier in lockstep
  with `tableHostIn`'s `place` / `allocateIn (allocateNatural · len)`, or
  trapping cleanly in `setFrontierStore b g oomFrontierMark` on OOM.
- `retypeRaw` saves and restores scratch word 0 (`memory[0..3]`) verbatim on
  every returning path (`0 < b'.mem.pages`), and OOM traps propagate directly
  before `retypeRaw` runs.

Follows the Joint Table Team Rule: exports `HelperEntry tablePrimitives tableHostIn`
(`entry`) without adding any standalone per-family `MeetsContract` theorem.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.StringSize

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.StringRead
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerStringRead FirTalos.Binary.StringReadContract
open FirTalos.Binary.StringReadContractAll FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw (run_trap_of_wp_closed)
open FirTalos.Binary.LinkerNatArith (allocateOneLimb_invariants)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Resident.Reuse (pagesFor)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok linkModule_runs
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyStepsPlanned applyPersistentPlan isTailCallStep
  requiresMaterializedBodies helperTailCalls transform from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private calls_of_declCalls declCalls decodePhysicalLanes_singleton decodePhysicalLane_word32
  decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private implementationHelperNames internalizeSelected
  from Fir.Wasm.Emit.ResidentString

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

/-! ## Section 1: Declarations, signatures, and `Served tablePrimitives tableHostIn` -/

/-- The two `Nat`-returning `String` size externals. -/
def StringSizeDecl (n : Name) : Prop :=
  n = ``String.utf8ByteSize ∨ n = ``String.length

/-- The top-level resident helper emitted for each `StringSizeDecl`. -/
def stringSizeHelper (n : Name) : FwFunction :=
  if n == ``String.utf8ByteSize then ResidentString.utf8ByteSizeFunction
  else ResidentString.publicLengthFunction

/-- Signature-only typing predicate for `String.utf8ByteSize` and `String.length`
returning `.tobject` (zero conditions on call arguments). -/
def StringSizeTyped (m : Spec.Module) (n : Name) : Prop :=
  StringSizeDecl n ∧
  ∃ d attr p0,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0] ∧ p0.borrow = true ∧
    ImpureType.ofExpr? d.type = some .tobject

private theorem stringSize_not_arrayRead {n : Name} (h : StringSizeDecl n) :
    isArrayRead n = false := by
  rcases h with rfl | rfl <;> rfl

private theorem stringSize_not_flat {n : Name} (h : StringSizeDecl n) :
    ¬ FirTalos.Binary.ExternalNames.Flat n := by
  rintro ⟨s, hs⟩
  rcases h with rfl | rfl <;> cases hs

private theorem stringSize_helper_name {n : Name} (h : StringSizeDecl n) :
    (stringSizeHelper n).name = ResidentString.externalName n := by
  rcases h with rfl | rfl <;> rfl

private theorem stringSize_helper_invariants {n : Name} (h : StringSizeDecl n) :
    ReadHelperInvariants (stringSizeHelper n) := by
  rcases h with rfl | rfl
  · exact stringUtf8ByteSize_invariants
  · exact stringLength_invariants

private theorem stringSize_to_stringRead {n : Name} (h : StringSizeDecl n) :
    StringReadDecl n := by
  rcases h with rfl | rfl <;> simp [StringReadDecl]

/-- Any accepted compiled external declaration returning `.tobject` with
`Spec.isPanicCore n attr = false` yields `OrdinaryExternalImport hosted l n`. -/
theorem ordinaryExternalImport_of_tobject {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact} {before : FwModule}
    {n : Name} {d : Spec.Decl} {attr : ExternAttrData} {l : Nat}
    (prog : ProgramFacts mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (warm : WarmImports art hosted before)
    (found : mod.program.findDecl? n = some d)
    (ext : d.value = .extern attr)
    (notPanic : Spec.isPanicCore n attr = false)
    (hRet : ImpureType.ofExpr? d.type = some .tobject) :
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
        have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .tobject hRet
        have hArr : Fir.Wasm.resultKinds d.type = .ok #[.tobject] := by
          unfold Fir.Wasm.resultKinds
          rw [hAbi]; rfl
        have hEqR : s.signature.results = #[.tobject] := (Except.ok.inj (hArr.symm.trans hResKinds)).symm
        simp [hEqR]
      refine ⟨hResSz, fun ts hTs => ?_⟩
      cases Option.some.inj (hTs.symm.trans hMetaEq)
      simp only [meta_, dName]
      exact notPanic
  exact ⟨fun s hAt hKey => (hImp s hAt hKey).1, fun s ts hAt hKey hTs => (hImp s hAt hKey).2 ts hTs⟩

/-- Unconditional `tablePrimitives` totality for `String.utf8ByteSize` and `String.length`
with `.tobject` return type (covering both immediate `< 2^31` and heap-allocated `≥ 2^31`). -/
theorem stringSize_total {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat)
    (t : StringSizeTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨hDecl, d, attr, p0, found, ext, _, ps, hB0, hRet⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have hPriv : q.publicIO = false := by
    rw [← io]; exact prog.priv q.name d found attr ext
  have hMode : q.resultMode = .owned := by
    have hM := (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found
    rw [← mode, hM]
    rcases hDecl with hN | hN <;> (rw [hN]; rfl)
  have hRes : q.result = .tobject := Option.some.inj (result.symm.trans hRet)
  have hPs : q.params = #[p0] := params.trans ps
  have hSz : q.args.size = 1 := by
    have h := (Spec.RC.bindParams_typed bound).1
    rw [hPs] at h
    simpa using h.symm
  obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => exact ⟨a, Array.toList_inj.mp (by simpa using hL)⟩
      | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  unfold Spec.Request.typed at typed
  rw [hPriv, hArgs] at typed
  have hArgTypes : Spec.argTypes .bits32 q.name = some [.string] := by
    rcases hDecl with hN | hN <;> (rw [hN]; rfl)
  rw [hArgTypes] at typed
  simp only [Bool.false_or, Bool.and_eq_true] at typed
  have hAdm0 : Spec.ArgType.admits h v0 .string = true := by
    have hAll := typed.1.2
    change ([Spec.ArgType.string].zip [v0]).all (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true] at hAll
    exact hAll
  obtain ⟨l, c, str, rfl, hCell, hObj⟩ :
      ∃ l c str, v0 = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .string str := by
    cases v0 with
    | object ov =>
      cases ov with
      | heap l =>
        simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm0
        cases hC : h[l]? with
        | none => rw [hC] at hAdm0; cases hAdm0
        | some c =>
          rw [hC] at hAdm0; dsimp only at hAdm0
          cases hO : c.object with
          | string str => exact ⟨l, c, str, rfl, hC, hO⟩
          | _ => rw [hO] at hAdm0; cases hAdm0
      | tagged _ _ => cases hAdm0
    | scalar _ | erased => cases hAdm0
  have hLiveL : Spec.LiveAt h l :=
    live l (.root (v := .object (.heap l)) (by rw [hArgs]; simp) rfl)
  obtain ⟨c', hCell', hCLive⟩ := hLiveL
  rw [hCell] at hCell'; cases hCell'
  cases c with
  | mk obj rc pers frz liveFlag =>
    simp only at hObj hCLive
    subst hObj; subst hCLive
    have hLent : allLent q.params q.args = true := by
      simp [allLent, hPs, hArgs, hB0]
    have hCont : contents h q.args = some [.leaf (.string str)] := by
      simp [contents, hArgs, content, hCell, isLeaf]
    have hNotArr : isArrayRead q.name = false := stringSize_not_arrayRead hDecl
    let outVal : Nat := if q.name == ``String.utf8ByteSize then str.utf8ByteSize else str.length
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string str)]) = some (Leaf.give outVal) := by
      rcases hDecl with hN | hN <;>
        (rw [hN]; change fn1 _ [.leaf (.string str)] = some (Leaf.give _);
          simp [outVal, hN, fn1, fn1?, Leaf.read])
    have hObjMatch : (build h (Leaf.give outVal)).2.matchesType .tobject = true := by
      unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
    refine ⟨(build h (Leaf.give outVal)).2, (build h (Leaf.give outVal)).1, ?_⟩
    simp only [tablePrimitives, Contract.Primitives.select, hNotArr, Bool.false_eq_true, ↓reduceIte]
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    simp [hLent, hMode, hCont, hTab, Leaf.allowed, hRes, hObjMatch,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]

/-- Complete unconditional `Served` proof over `tableHostIn` for `String.utf8ByteSize`
and `String.length`. -/
theorem stringSize_served : Served tablePrimitives tableHostIn StringSizeTyped :=
  .released fun w prog t wf typed live _ => stringSize_total prog w t wf typed live

/-! ## Section 2: Linker installation (`stringSizeInstalled`) and dependency shipping (`Kept`) -/

/-- `Rooted` helper property for `stringSizeHelper n` directly from `Has out.functions (stringReadHelpers n)`
plus the presence of `ResidentNumeric.makeNaturalName` in `out.functions`. -/
private theorem stringSizeHelper_rooted_of_has {out : FwModule} {n : Name}
    (hDecl : StringSizeDecl n) (hHas : Has out.functions (stringReadHelpers n))
    (hMkMem : ∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName) :
    Rooted out.functions (stringSizeHelper n) := by
  have hMem : ∀ d ∈ stringReadHelpers n, ∃ g ∈ out.functions, g.name = d.name := fun d hd =>
    let ⟨g, hG, hSame⟩ := hHas d hd; ⟨g, hG, hSame.name⟩
  have hInv := stringSize_helper_invariants hDecl
  have hHere : Has out.functions [stringSizeHelper n] := by
    intro f hf
    cases List.mem_singleton.mp hf
    apply hHas
    rcases hDecl with rfl | rfl <;> simp [stringSizeHelper, stringReadHelpers]
  refine ⟨hHere _ (by simp), hInv.settled, ?_, hInv.helper, hInv.real⟩
  rcases hDecl with rfl | rfl
  · change Calls _ ResidentString.utf8ByteSizeFunction.body
    refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
    have hL : declCalls ResidentString.utf8ByteSizeFunction.body =
        [ResidentString.validateName, ResidentString.byteLengthName,
         ResidentNumeric.makeNaturalName] := rfl
    rw [hL] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hMem ResidentString.validateFunction (by simp [stringReadHelpers])
    · exact hMem ResidentString.byteLengthFunction (by simp [stringReadHelpers])
    · exact hMkMem
  · change Calls _ ResidentString.publicLengthFunction.body
    refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
    have hL : declCalls ResidentString.publicLengthFunction.body =
        [ResidentString.externalName `String.Internal.length] := rfl
    rw [hL] at h
    rw [List.mem_singleton.mp h]
    exact hMem ResidentString.lengthFunction (by simp [stringReadHelpers])

/-- Numeric-family helpers installed unconditionally at `.numericAvailable`. -/
def numericNaturalDeps : List FwFunction :=
  [ResidentNumeric.makeNaturalFunction, ResidentNumeric.allocateOneLimbFunction]

/-- `.numericAvailable` unconditionally installs both `ResidentNumeric.makeNaturalFunction` and
`ResidentNumeric.allocateOneLimbFunction` as `Rooted` functions in `out.functions`. -/
private theorem numericAvailable_installs_naturalDeps {m out : FwModule}
    (ok : applyStep false .numericAvailable m = .ok out) :
    ∀ d ∈ numericNaturalDeps, Rooted out.functions d := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  have hPost :
      (∃ g ∈ out.functions, g.name = ResidentAllocator.allocateName) ∧
      ResidentNumeric.makeNaturalFunction ∈ out.functions ∧
      ResidentNumeric.allocateOneLimbFunction ∈ out.functions := by
    have hP : Post (fun o =>
        (∃ g ∈ o.functions, g.name = ResidentAllocator.allocateName) ∧
        ResidentNumeric.makeNaturalFunction ∈ o.functions ∧
        ResidentNumeric.allocateOneLimbFunction ∈ o.functions)
        (ResidentNumeric.internalizeAvailable m false) := by
      unfold ResidentNumeric.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.keep fun _ _ => ?_ | dsimp only
      refine ⟨?_,
        Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions])),
        Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions]))⟩
      have hAllocTrue : m.functions.any (·.name == ResidentAllocator.allocateName) = true := by
        assumption
      obtain ⟨idx, hLt, hAt⟩ := Array.any_eq_true.mp hAllocTrue
      refine ⟨_, Array.mem_append_left _ (Array.mem_append_left _
        (Array.mem_map_of_mem (Array.getElem_mem hLt))), ?_⟩
      exact eq_of_beq hAt
    exact hP out ok'
  obtain ⟨hAllocMem, hMkMem, hOneMem⟩ := hPost
  intro d hd
  simp only [numericNaturalDeps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine ⟨⟨_, hMkMem, .refl _⟩, numericMakeNatural_invariants.settled, ?_,
      numericMakeNatural_invariants.helper, numericMakeNatural_invariants.real⟩
    refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
    have hL : declCalls ResidentNumeric.makeNaturalFunction.body =
        [ResidentNumeric.allocateOneLimbName, ResidentNumeric.allocateOneLimbName] := rfl
    rw [hL] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨_, hOneMem, rfl⟩
  · refine ⟨⟨_, hOneMem, .refl _⟩, allocateOneLimb_invariants.settled, ?_,
      allocateOneLimb_invariants.helper, allocateOneLimb_invariants.real⟩
    refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
    have hL : declCalls ResidentNumeric.allocateOneLimbFunction.body =
        [ResidentAllocator.allocateName] := by decide +kernel
    rw [hL, List.mem_singleton] at h
    subst h
    exact hAllocMem

/-- Step invariant: `.stringOperations` never appears, and either `makeNaturalName` is
already in `m.functions` or `.numericAvailable` precedes `.stringOperationsAvailable`. -/
def MakeNatBeforeString : StepInv := fun _ ss m =>
  (∀ s ∈ ss, s ≠ .stringOperations) ∧
  ((∃ g ∈ m.functions, g.name = ResidentNumeric.makeNaturalName) ∨
   ∃ pre post, ss = pre ++ .numericAvailable :: post ∧ .stringOperationsAvailable ∉ pre)

private theorem splitList {α : Type} {a b pre post : List α} {x : α}
    (hEq : a ++ b = pre ++ x :: post) :
    (∃ pre1 post1, a = pre1 ++ x :: post1 ∧ pre = pre1) ∨
    (∃ pre2, pre = a ++ pre2 ∧ b = pre2 ++ x :: post) := by
  induction a generalizing pre with
  | nil => exact .inr ⟨pre, rfl, by simpa using hEq⟩
  | cons hd tl ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, _⟩ := hEq
      exact .inl ⟨[], tl, rfl, rfl⟩
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, hTail⟩ := hEq
      rcases ih hTail with ⟨pre1, post1, hA, hP⟩ | ⟨pre2, hP, hB⟩
      · exact .inl ⟨hd :: pre1, post1, by simp [hA], by simp [hP]⟩
      · exact .inr ⟨pre2, by simp [hP], hB⟩

private theorem applyStep_keeps_name {s : ResidentLinker.Step} {m out : FwModule} {nm : Name}
    (light : isTailCallStep s = false)
    (hIn : ∃ g ∈ m.functions, g.name = nm)
    (ok : applyStep false s m = .ok out) :
    ∃ g ∈ out.functions, g.name = nm := by
  have hSteps : applySteps false [s] m = .ok out := by
    rw [applySteps, ok]; rfl
  have track := steps_track (W := fun _ => False) [s]
    (fun t mem => ⟨by rw [List.mem_singleton.mp mem]; exact light, fun _ x => x.elim⟩) m out hSteps
  obtain ⟨g, memG, eqG⟩ := hIn
  obtain ⟨g', memG', nameEq⟩ := track.names g memG
  exact ⟨g', memG', nameEq.trans eqG⟩

private theorem makeNatBeforeString_invariant (source : FwModule) :
    PlanInvariant (MakeNatBeforeString source) where
  probe {ss m} h := by
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨g, memG, eqG⟩ | hPend
    · left
      refine ⟨{ g with body := [] }, ?_, eqG⟩
      exact Array.mem_push_of_mem _ (Array.mem_map_of_mem memG)
    · exact .inr hPend
  step {s ss m out} light h ok := by
    refine ⟨fun t ht => h.1 t (List.mem_cons_of_mem s ht), ?_⟩
    rcases h.2 with hIn | ⟨pre, post, hEq, hNoStr⟩
    · exact .inl (applyStep_keeps_name light hIn ok)
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        left
        have hR := numericAvailable_installs_naturalDeps ok ResidentNumeric.makeNaturalFunction
          (by simp [numericNaturalDeps])
        obtain ⟨g, memG, sameG⟩ := hR.here
        exact ⟨g, memG, sameG.name⟩
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact .inr ⟨pre', post, rfl, fun hMem => hNoStr (List.mem_cons_of_mem _ hMem)⟩
  tails {s ss m} k hTail h := by
    refine ⟨fun t ht => h.1 t (List.mem_cons_of_mem s ht), ?_⟩
    rcases h.2 with ⟨g, memG, eqG⟩ | ⟨pre, post, hEq, hNoStr⟩
    · left
      obtain ⟨idx, hLt, rfl⟩ := Array.mem_iff_getElem.mp memG
      refine ⟨(helperTailCalls k m).functions[idx]'(by simp [helperTailCalls, hLt]),
        Array.getElem_mem (by simp [helperTailCalls, hLt]), ?_⟩
      simp only [helperTailCalls, Array.getElem_mapIdx]
      split
      · exact eqG
      · unfold TailCall.rewriteFunction; split <;> exact eqG
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, _⟩ := hEq
        simp [isTailCallStep] at hTail
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact .inr ⟨pre', post, rfl, fun hMem => hNoStr (List.mem_cons_of_mem _ hMem)⟩
  plan {xs ss m out} light h ok := by
    refine ⟨fun t ht => h.1 t (List.mem_append_right _ ht), ?_⟩
    rcases persistentPlan xs m out ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil, List.nil_append] at h
      exact h.2
    · rcases h.2 with ⟨g, memG, eqG⟩ | ⟨pre, post, hEq, hNoStr⟩
      · left
        have hInP : ∃ g ∈ p.functions, g.name = ResidentNumeric.makeNaturalName := by
          have track := steps_track (W := fun _ => False) xs.toList
            (fun t mem => ⟨light t (by simpa using mem), fun _ x => x.elim⟩) (probeModule m) p r.steps
          have hInProbe : { g with body := [] } ∈ (probeModule m).functions :=
            Array.mem_push_of_mem _ (Array.mem_map_of_mem memG)
          obtain ⟨g', memG', nameEq⟩ := track.names _ hInProbe
          exact ⟨g', memG', nameEq.trans eqG⟩
        exact plan_probed_helper_local r light numericMakeNatural_invariants.helper hInP
      · rcases splitList hEq with ⟨pre1, post1, hXs, _⟩ | ⟨pre2, rfl, hSs⟩
        · left
          have hRootP : Rooted p.functions ResidentNumeric.makeNaturalFunction := by
            have hStepNum : ∀ (steps : List ResidentLinker.Step)
                (_ : ∀ s ∈ steps, isTailCallStep s = false) {a b : FwModule},
                applySteps false steps a = .ok b →
                ∀ p1 p2, steps = p1 ++ .numericAvailable :: p2 →
                Rooted b.functions ResidentNumeric.makeNaturalFunction := by
              intro steps
              induction steps with
              | nil => intro _ _ _ _ p1 _ hE; cases p1 <;> simp at hE
              | cons s tl ih =>
                intro lS a b ok p1 p2 hE
                rw [applySteps] at ok
                obtain ⟨mid, h1, h2⟩ := bind_ok ok
                have lTl : ∀ t ∈ tl, isTailCallStep t = false := fun t ht => lS t (List.mem_cons_of_mem s ht)
                cases p1 with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at hE
                  obtain ⟨rfl, rfl⟩ := hE
                  have hR := numericAvailable_installs_naturalDeps h1 ResidentNumeric.makeNaturalFunction
                    (by simp [numericNaturalDeps])
                  have track := steps_track (W := fun _ => False) tl
                    (fun t mem => ⟨lTl t mem, fun _ x => x.elim⟩) mid b h2
                  exact hR.next track.stay track.names
                | cons q0 p1' =>
                  simp only [List.cons_append, List.cons.injEq] at hE
                  obtain ⟨rfl, rfl⟩ := hE
                  exact ih lTl h2 p1' p2 rfl
            exact hStepNum xs.toList (fun s hs => light s (by simpa using hs)) r.steps pre1 post1 hXs
          have hRootOut := plan_rooted_of_probe_local r light hRootP
          obtain ⟨g, memG, sameG⟩ := hRootOut.here
          exact ⟨g, memG, sameG.name⟩
        · exact .inr ⟨pre2, post, hSs, fun hMem => hNoStr (List.mem_append_right _ hMem)⟩

private theorem makeNatBeforeString_start {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (_ : compileBinaryArtifact program entries = .ok art)
    (_ : ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d))
    (_ : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    MakeNatBeforeString (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s := by
  have hSplitNum : (Linker.artifactFrontPolicy art entries).steps.toList =
      (ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
      .numericAvailable ::
      [.bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
       .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
       .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals,
       .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
      ResidentLinker.closedApplicationFamilySteps, Array.toList_append]
  refine ⟨?_, .inr ⟨(ResidentLinker.availableCommonSteps (prepare art.source)).toList, _, hSplitNum, ?_⟩⟩
  · intro st hMem hEq
    subst hEq
    rw [hSplitNum] at hMem
    rcases List.mem_append.mp hMem with hC | hF
    · unfold ResidentLinker.availableCommonSteps at hC
      have hIn := (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
      simp [ResidentLinker.commonSteps] at hIn
    · simp at hF
  · intro hIn
    unfold ResidentLinker.availableCommonSteps at hIn
    have hC := (Array.mem_filter.mp (Array.mem_toList_iff.mp hIn)).1
    simp [ResidentLinker.commonSteps] at hC

/-- Complete `HelperInstalled` for `String.utf8ByteSize` and `String.length`. -/
def stringSizeInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ StringSizeDecl n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringSizeDecl n ∧
        p = [.call (.declaration (stringSizeHelper n).name)] ∧ fs = [stringSizeHelper n]) :=
  .of_steps MakeNatBeforeString (fun _ _ _ => True) makeNatBeforeString_invariant (fun _ => .any)
    (fun ok install front => ⟨makeNatBeforeString_start ok install front, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hDecl⟩ s nc light ss m out ready run
      have hSD := stringSize_to_stringRead hDecl
      have hNoS1 : s ≠ .stringOperations := ready.1 s (by simp)
      have mkSame : Slots n n m.functions out.functions →
          StepAt (fun p fs => ∃ k, CallTarget.declaration n = CallTarget.declaration k ∧
            StringSizeDecl k ∧ p = [.call (.declaration (stringSizeHelper k).name)] ∧
            fs = [stringSizeHelper k]) (.declaration n) m out := fun rows => by
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      by_cases hS2 : s = .stringOperationsAvailable
      · rcases stringRead_step_installs (.inr hS2) hSD run with hId | ⟨hHas, hSl⟩
        · exact mkSame hId
        · have hMkIn : ∃ g ∈ m.functions, g.name = ResidentNumeric.makeNaturalName := by
            rcases ready.2 with hIn | ⟨pre, post, hEq, hNoStr⟩
            · exact hIn
            · subst hS2
              cases pre with
              | nil => simp at hEq
              | cons p0 pre' =>
                simp only [List.cons_append, List.cons.injEq] at hEq
                exact absurd (hEq.1 ▸ List.mem_cons_self) hNoStr
          have hMkOut : ∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName :=
            applyStep_keeps_name light hMkIn run
          rw [← stringSize_helper_name hDecl] at hSl
          refine ⟨_, .inr ⟨[stringSizeHelper n], ⟨n, rfl, hDecl, rfl, rfl⟩,
            by simpa using stringSizeHelper_rooted_of_has hDecl hHas hMkOut,
            by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          exact ⟨g, there, (slot cells).2⟩
      · exact mkSame (stringRead_other_step_slots_id nc light hNoS1 hS2 hSD run))
    (by
      rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl⟩ _ there
      exact there _ rfl)

/-- String-family helpers installed at `.stringOperationsAvailable` for `StringSizeDecl n`. -/
def stringSizeAll (n : Name) : List FwFunction :=
  if n == ``String.utf8ByteSize then
    ResidentString.utf8ByteSizeFunction :: stringCompareDeps
  else
    [ResidentString.publicLengthFunction,
     ResidentString.lengthFunction,
     ResidentString.countLeadingFunction,
     ResidentString.makeNatural32Function,
     ResidentString.expectedAllocationFunction,
     ResidentString.validateFunction,
     ResidentString.byteLengthFunction]

private theorem stringSizeAll_invariants {n : Name} (hDecl : StringSizeDecl n) :
    ∀ f ∈ stringSizeAll n, ReadHelperInvariants f := by
  intro f hf
  rcases hDecl with rfl | rfl
  · change f ∈ ResidentString.utf8ByteSizeFunction :: stringCompareDeps at hf
    simp only [stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact stringUtf8ByteSize_invariants
    · exact stringExpectedAlloc_invariants
    · exact stringValidate_invariants
    · exact stringByteLength_invariants
  · change f ∈ [ResidentString.publicLengthFunction, ResidentString.lengthFunction,
      ResidentString.countLeadingFunction, ResidentString.makeNatural32Function,
      ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
      ResidentString.byteLengthFunction] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stringLength_invariants
    · exact stringInternalLength_invariants
    · exact stringCountLeading_invariants
    · exact stringMakeNat32_invariants
    · exact stringExpectedAlloc_invariants
    · exact stringValidate_invariants
    · exact stringByteLength_invariants

private theorem numericNaturalDeps_invariants :
    ∀ f ∈ numericNaturalDeps, ReadHelperInvariants f := by
  intro f hf
  simp only [numericNaturalDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact numericMakeNatural_invariants
  · exact allocateOneLimb_invariants

private theorem stringOpAvailable_installs_stringSize {n : Name} (hDecl : StringSizeDecl n)
    {m out : FwModule} (hImp : HasExtImport n m)
    (hMkIn : ∃ g ∈ m.functions, g.name = ResidentNumeric.makeNaturalName)
    (ok : applyStep false .stringOperationsAvailable m = .ok out) :
    ∀ d ∈ stringSizeAll n, Rooted out.functions d := by
  have hMkMem : ∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName :=
    applyStep_keeps_name rfl hMkIn ok
  have hInDecl : n ∈ ResidentString.availableExternalDeclarations := by
    rcases hDecl with rfl | rfl <;> decide +kernel
  obtain ⟨imp, hMem, hKey⟩ := hImp
  obtain ⟨idxImp, hLtImp, hAtImp⟩ := Array.mem_iff_getElem.mp hMem
  have hAny : m.imports.any (·.declaration? == some n) = true :=
    Array.any_eq_true.mpr ⟨idxImp, hLtImp, by rw [hAtImp]; simp [Fir.Wasm.Import.declaration?, hKey]⟩
  set ds := ResidentString.availableExternalDeclarations.filter
    (fun d => m.imports.any (·.declaration? == some d))
  have hInDs : n ∈ ds := Array.mem_filter.mpr ⟨hInDecl, hAny⟩
  have hDsNonEmpty : ds.isEmpty = false := by
    cases hE : ds.isEmpty with
    | false => rfl
    | true =>
      have hNil : ds = #[] := Array.isEmpty_iff.mp hE
      rw [hNil] at hInDs
      exact absurd hInDs (by simp)
  have hDsContains : ds.contains n = true :=
    Array.contains_iff_exists_mem_beq.mpr ⟨n, hInDs, beq_self_eq_true n⟩
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  unfold ResidentString.internalizeAvailable at ok'
  dsimp only at ok'
  change (if ds.isEmpty = true then Except.ok m else internalizeSelected m ds false) =
    .ok out at ok'
  rw [hDsNonEmpty] at ok'
  simp only [Bool.false_eq_true, ↓reduceIte] at ok'
  have hHasInt : ∀ f ∈ ResidentString.internalFunctions, f ∈ out.functions := by
    have hP : Post (fun o => ∀ f ∈ ResidentString.internalFunctions, f ∈ o.functions)
        (internalizeSelected m ds false) := by
      unfold internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.keep fun _ _ => ?_ | dsimp only
      all_goals
        exact fun f hf => Array.mem_append_left _ (Array.mem_append_right _ hf)
    exact hP out ok'
  have hHasExt : ∀ f ∈ ResidentString.externalFunctions,
      (implementationHelperNames ds).contains f.name = true → f ∈ out.functions := by
    have hP : Post (fun o => ∀ f ∈ ResidentString.externalFunctions,
        (implementationHelperNames ds).contains f.name = true → f ∈ o.functions)
        (internalizeSelected m ds false) := by
      unfold internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.keep fun _ _ => ?_ | dsimp only
      all_goals
        intro f hf hC
        exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hf, hC⟩)
    exact hP out ok'
  have hImplMem : ∀ d ∈ ds, ResidentString.externalName d ∈ implementationHelperNames ds := by
    intro d hd
    unfold implementationHelperNames
    dsimp only
    repeat' apply mem_if_addUnique_left
    exact Array.mem_map_of_mem hd
  have hImplIntLen : ds.contains ``String.length = true →
      ResidentString.externalName `String.Internal.length ∈ implementationHelperNames ds := by
    intro hC
    unfold implementationHelperNames
    dsimp only
    apply mem_if_addUnique_left
    apply mem_if_addUnique_left
    apply mem_if_addUnique_left
    apply mem_if_addUnique_left
    simp only [hC, ↓reduceIte]
    exact mem_addUnique_self (α := Name) _ _
  have hOwnIn : ∃ g ∈ out.functions, Same (stringSizeHelper n) g := by
    have hC : (implementationHelperNames ds).contains (stringSizeHelper n).name = true := by
      rw [stringSize_helper_name hDecl]
      exact Array.contains_iff_exists_mem_beq.mpr ⟨_, hImplMem _ hInDs, beq_self_eq_true _⟩
    have hMemExt : stringSizeHelper n ∈ ResidentString.externalFunctions := by
      rcases hDecl with rfl | rfl
      · change ResidentString.utf8ByteSizeFunction ∈ ResidentString.externalFunctions
        simp [ResidentString.externalFunctions]
      · change ResidentString.publicLengthFunction ∈ ResidentString.externalFunctions
        simp [ResidentString.externalFunctions]
    exact ⟨_, hHasExt _ hMemExt hC, .refl _⟩
  have hIntIn : ∀ f ∈ ResidentString.internalFunctions, ∃ g ∈ out.functions, Same f g :=
    fun f hf => ⟨f, hHasInt f hf, .refl _⟩
  have hExpMem : ∃ g ∈ out.functions, g.name = ResidentString.expectedAllocationName :=
    ⟨ResidentString.expectedAllocationFunction,
      hHasInt ResidentString.expectedAllocationFunction (by simp [ResidentString.internalFunctions]), rfl⟩
  have hValMem : ∃ g ∈ out.functions, g.name = ResidentString.validateName :=
    ⟨ResidentString.validateFunction,
      hHasInt ResidentString.validateFunction (by simp [ResidentString.internalFunctions]), rfl⟩
  have hLenMem : ∃ g ∈ out.functions, g.name = ResidentString.byteLengthName :=
    ⟨ResidentString.byteLengthFunction,
      hHasInt ResidentString.byteLengthFunction (by simp [ResidentString.internalFunctions]), rfl⟩
  have hCntMem : ∃ g ∈ out.functions, g.name = ResidentString.countLeadingName :=
    ⟨ResidentString.countLeadingFunction,
      hHasInt ResidentString.countLeadingFunction (by simp [ResidentString.internalFunctions]), rfl⟩
  have hMk32Mem : ∃ g ∈ out.functions, g.name = ResidentString.makeNatural32Name :=
    ⟨ResidentString.makeNatural32Function,
      hHasInt ResidentString.makeNatural32Function (by simp [ResidentString.internalFunctions]), rfl⟩
  have hRootOf : ∀ (f : FwFunction), (∃ g ∈ out.functions, Same f g) →
      ReadHelperInvariants f →
      Calls (fun nm => ∃ g ∈ out.functions, g.name = nm) f.body → Rooted out.functions f :=
    fun _ hHere hInv hCalls => ⟨hHere, hInv.settled, hCalls, hInv.helper, hInv.real⟩
  have hExpRoot : Rooted out.functions ResidentString.expectedAllocationFunction :=
    hRootOf _ (hIntIn _ (by simp [ResidentString.internalFunctions])) stringExpectedAlloc_invariants
      (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
  have hValRoot : Rooted out.functions ResidentString.validateFunction := by
    refine hRootOf _ (hIntIn _ (by simp [ResidentString.internalFunctions])) stringValidate_invariants
      (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
    have hL : declCalls ResidentString.validateFunction.body =
        [ResidentString.expectedAllocationName] := rfl
    rw [hL, List.mem_singleton] at h; subst h; exact hExpMem
  have hByteLenRoot : Rooted out.functions ResidentString.byteLengthFunction :=
    hRootOf _ (hIntIn _ (by simp [ResidentString.internalFunctions])) stringByteLength_invariants
      (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
  intro d hd
  rcases hDecl with rfl | rfl
  · change d ∈ ResidentString.utf8ByteSizeFunction :: stringCompareDeps at hd
    simp only [stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · refine hRootOf _ hOwnIn stringUtf8ByteSize_invariants
        (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.utf8ByteSizeFunction.body =
          [ResidentString.validateName, ResidentString.byteLengthName,
           ResidentNumeric.makeNaturalName] := rfl
      rw [hL] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hValMem
      · exact hLenMem
      · exact hMkMem
    · exact hExpRoot
    · exact hValRoot
    · exact hByteLenRoot
  · change d ∈ [ResidentString.publicLengthFunction, ResidentString.lengthFunction,
      ResidentString.countLeadingFunction, ResidentString.makeNatural32Function,
      ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
      ResidentString.byteLengthFunction] at hd
    have hIntLenIn : ∃ g ∈ out.functions, Same ResidentString.lengthFunction g := by
      have hC : (implementationHelperNames ds).contains ResidentString.lengthFunction.name = true :=
        Array.contains_iff_exists_mem_beq.mpr ⟨_, hImplIntLen hDsContains, beq_self_eq_true _⟩
      exact ⟨_, hHasExt _ (by simp [ResidentString.externalFunctions]) hC, .refl _⟩
    have hIntLenMem : ∃ g ∈ out.functions, g.name = ResidentString.externalName `String.Internal.length :=
      let ⟨g, hG, hS⟩ := hIntLenIn; ⟨g, hG, hS.name⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine hRootOf _ hOwnIn stringLength_invariants
        (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.publicLengthFunction.body =
          [ResidentString.externalName `String.Internal.length] := rfl
      rw [hL, List.mem_singleton] at h; subst h; exact hIntLenMem
    · refine hRootOf _ hIntLenIn stringInternalLength_invariants
        (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.lengthFunction.body =
          [ResidentString.validateName, ResidentString.byteLengthName,
           ResidentString.countLeadingName, ResidentString.makeNatural32Name] := rfl
      rw [hL] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact hValMem
      · exact hLenMem
      · exact hCntMem
      · exact hMk32Mem
    · exact hRootOf _ (hIntIn _ (by simp [ResidentString.internalFunctions])) stringCountLeading_invariants
        (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
    · refine hRootOf _ (hIntIn _ (by simp [ResidentString.internalFunctions])) stringMakeNat32_invariants
        (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.makeNatural32Function.body =
          [ResidentNumeric.makeNaturalName] := rfl
      rw [hL, List.mem_singleton] at h; subst h; exact hMkMem
    · exact hExpRoot
    · exact hValRoot
    · exact hByteLenRoot

/-- Across straight-line `applySteps`, `.numericAvailable` installs `numericNaturalDeps` and
`.stringOperationsAvailable` installs `stringSizeAll n` (when `HasExtImport n` and `makeNaturalName`
is present or `.numericAvailable` ran earlier). -/
private theorem steps_stringSize_progress {n : Name} (hDecl : StringSizeDecl n)
    (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false) :
    ∀ {m out : FwModule},
      applySteps false steps m = .ok out →
      (∀ pre post, steps = pre ++ .stringOperationsAvailable :: post →
        (∀ s ∈ pre, PreStringStep s) → HasExtImport n m →
        ((∃ g ∈ m.functions, g.name = ResidentNumeric.makeNaturalName) ∨ .numericAvailable ∈ pre) →
        ∀ d ∈ stringSizeAll n, Rooted out.functions d) ∧
      (∀ pre post, steps = pre ++ .numericAvailable :: post →
        ∀ d ∈ numericNaturalDeps, Rooted out.functions d) := by
  induction steps with
  | nil =>
    intro m out ok
    rw [applySteps] at ok; cases ok
    refine ⟨fun pre _ hEq _ _ _ => by cases pre <;> simp at hEq,
      fun pre _ hEq => by cases pre <;> simp at hEq⟩
  | cons s xs ih =>
    intro m out ok
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have lightRest : ∀ t ∈ xs, isTailCallStep t = false := fun t ht => light t (List.mem_cons_of_mem s ht)
    obtain ⟨ihStr, ihNum⟩ := ih lightRest rest
    refine ⟨?_, ?_⟩
    · intro pre post hEq hPre hM hMk
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        have hMkM : ∃ g ∈ m.functions, g.name = ResidentNumeric.makeNaturalName := by
          rcases hMk with hIn | hBad
          · exact hIn
          · cases hBad
        have hRootA := stringOpAvailable_installs_stringSize hDecl hM hMkM first
        have track := steps_track (W := fun _ => False) xs
          (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
        exact fun d hd => (hRootA d hd).next track.stay track.names
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        have hA := preStringStep_keeps_import (stringSize_to_stringRead hDecl) (hPre s (by simp)) hM first
        have hMkA : (∃ g ∈ a.functions, g.name = ResidentNumeric.makeNaturalName) ∨
            .numericAvailable ∈ pre' := by
          rcases hMk with hIn | hMemPre
          · exact .inl (applyStep_keeps_name (light s (by simp)) hIn first)
          · rcases List.mem_cons.mp hMemPre with rfl | hTail
            · left
              have hR := numericAvailable_installs_naturalDeps first ResidentNumeric.makeNaturalFunction
                (by simp [numericNaturalDeps])
              obtain ⟨g, memG, sameG⟩ := hR.here
              exact ⟨g, memG, sameG.name⟩
            · exact .inr hTail
        exact ihStr pre' post rfl (fun t ht => hPre t (List.mem_cons_of_mem s ht)) hA hMkA
    · intro pre post hEq
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        have hRootA := numericAvailable_installs_naturalDeps first
        have track := steps_track (W := fun _ => False) xs
          (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
        exact fun d hd => (hRootA d hd).next track.stay track.names
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact ihNum pre' post rfl

/-- Across `applyStepsPlanned`, both `stringSizeAll n` (when `HasExtImport n`) and
`numericNaturalDeps` become `Rooted` and stay `Rooted` to the end. -/
private theorem planned_stringSize_rooted {n : Name} (hDecl : StringSizeDecl n) (k : Nat)
    (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) {m out : FwModule},
      (∀ s ∈ pending, isTailCallStep s = false) →
      applyStepsPlanned k steps pending m = .ok out →
      (∀ pre post, pending.toList ++ steps = pre ++ .stringOperationsAvailable :: post →
        (∀ s ∈ pre, PreStringStep s) → HasExtImport n m →
        ((∃ g ∈ m.functions, g.name = ResidentNumeric.makeNaturalName) ∨ .numericAvailable ∈ pre) →
        ∀ d ∈ stringSizeAll n, Rooted out.functions d) ∧
      ((∀ d ∈ stringSizeAll n, Rooted m.functions d) →
        ∀ d ∈ stringSizeAll n, Rooted out.functions d) ∧
      (∀ pre post, pending.toList ++ steps = pre ++ .numericAvailable :: post →
        ∀ d ∈ numericNaturalDeps, Rooted out.functions d) ∧
      ((∀ d ∈ numericNaturalDeps, Rooted m.functions d) →
        ∀ d ∈ numericNaturalDeps, Rooted out.functions d) := by
  have batchRoot : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {fs : List FwFunction},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      (∀ d ∈ fs, Rooted a.functions d) → ∀ d ∈ fs, Rooted b.functions d := by
    intro xs a b fs light ok hR d hd
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact hR d hd
    · exact plan_keeps_rooted r light (hR d hd)
  have batchInstallStr : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) →
      xs.toList = pre ++ .stringOperationsAvailable :: post →
      (∀ s ∈ pre, PreStringStep s) →
      applyPersistentPlan xs a = .ok b → HasExtImport n a →
      ((∃ g ∈ a.functions, g.name = ResidentNumeric.makeNaturalName) ∨ .numericAvailable ∈ pre) →
      ∀ d ∈ stringSizeAll n, Rooted b.functions d := by
    intro xs a b pre post light hEq hPre ok hImp hMk d hd
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · have hMkProbe : (∃ g ∈ (probeModule a).functions, g.name = ResidentNumeric.makeNaturalName) ∨
          .numericAvailable ∈ pre := by
        rcases hMk with ⟨g, memG, eqG⟩ | hMem
        · exact .inl ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem memG), eqG⟩
        · exact .inr hMem
      have hRootP := (steps_stringSize_progress hDecl xs.toList
        (fun s hs => light s (by simpa using hs)) r.steps).1
        pre post hEq hPre hImp hMkProbe d hd
      exact plan_rooted_of_probe_local r light hRootP
  have batchInstallNum : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) →
      xs.toList = pre ++ .numericAvailable :: post →
      applyPersistentPlan xs a = .ok b →
      ∀ d ∈ numericNaturalDeps, Rooted b.functions d := by
    intro xs a b pre post light hEq ok d hd
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · have hRootP := (steps_stringSize_progress hDecl xs.toList
        (fun s hs => light s (by simpa using hs)) r.steps).2
        pre post hEq d hd
      exact plan_rooted_of_probe_local r light hRootP
  have batchKeepsMk : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      (∃ g ∈ a.functions, g.name = ResidentNumeric.makeNaturalName) →
      ∃ g ∈ b.functions, g.name = ResidentNumeric.makeNaturalName := by
    intro xs a b light ok ⟨g, memG, eqG⟩
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨g, memG, eqG⟩
    · have track := steps_track (W := fun _ => False) xs.toList
        (fun t mem => ⟨light t (by simpa using mem), fun _ x => x.elim⟩) (probeModule a) p r.steps
      obtain ⟨g', memG', nameEq⟩ := track.names _ (Array.mem_push_of_mem _ (Array.mem_map_of_mem memG))
      exact plan_probed_helper_local r light numericMakeNatural_invariants.helper
        ⟨g', memG', nameEq.trans eqG⟩
  induction steps with
  | nil =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    refine ⟨fun pre post hEq hPre hImp hMk => batchInstallStr light (by simpa using hEq) hPre ok hImp hMk,
      fun hR => batchRoot light ok hR,
      fun pre post hEq => batchInstallNum light (by simpa using hEq) ok,
      fun hR => batchRoot light ok hR⟩
  | cons s xs ih =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨ihStrI, ihStrK, ihNumI, ihNumK⟩ := ih #[] (by simp) run
      have hTailKeep : ∀ {fs : List FwFunction}, (∀ d ∈ fs, Rooted a.functions d) →
          ∀ d ∈ fs, Rooted (helperTailCalls k a).functions d := fun hR d hd =>
        (tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k a).roots d (hR d hd)
      refine ⟨?_, fun hR => ihStrK (hTailKeep (batchRoot light first hR)),
        ?_, fun hR => ihNumK (hTailKeep (batchRoot light first hR))⟩
      · intro pre post hEq hPre hImp hMk
        rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihStrK (hTailKeep (batchInstallStr light hPend hPre first hImp hMk))
        · cases pre2 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, _⟩ := hTailEq; simp [isTailCallStep] at hTail
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            have hPrePend : ∀ t ∈ pending, PreStringStep t := fun t ht =>
              hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
            have hImpA := applyPersistentPlan_keeps_import (stringSize_to_stringRead hDecl) light hPrePend hImp first
            have hMkTail : (∃ g ∈ (helperTailCalls k a).functions, g.name = ResidentNumeric.makeNaturalName) ∨
                .numericAvailable ∈ pre2' := by
              have hMkOfA : (∃ g ∈ a.functions, g.name = ResidentNumeric.makeNaturalName) →
                  ∃ g ∈ (helperTailCalls k a).functions, g.name = ResidentNumeric.makeNaturalName := by
                rintro ⟨g, memG, eqG⟩
                obtain ⟨idx, hLt, rfl⟩ := Array.mem_iff_getElem.mp memG
                refine ⟨(helperTailCalls k a).functions[idx]'(by simp [helperTailCalls, hLt]),
                  Array.getElem_mem (by simp [helperTailCalls, hLt]), ?_⟩
                simp only [helperTailCalls, Array.getElem_mapIdx]
                split
                · exact eqG
                · unfold TailCall.rewriteFunction; split <;> exact eqG
              rcases hMk with hIn | hMemPre
              · exact .inl (hMkOfA (batchKeepsMk light first hIn))
              · rcases List.mem_append.mp hMemPre with hInPend | hInRest
                · obtain ⟨p1, p2, hPendSplit⟩ := List.append_of_mem hInPend
                  have hR := batchInstallNum light hPendSplit first ResidentNumeric.makeNaturalFunction
                    (by simp [numericNaturalDeps])
                  obtain ⟨g, memG, sameG⟩ := hR.here
                  exact .inl (hMkOfA ⟨g, memG, sameG.name⟩)
                · rcases List.mem_cons.mp hInRest with hEqS | hInPre2'
                  · rw [← hEqS] at hTail; simp [isTailCallStep] at hTail
                  · exact .inr hInPre2'
            exact ihStrI pre2' post (by simpa using hXs)
              (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem s ht))) hImpA hMkTail
      · intro pre post hEq
        rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihNumK (hTailKeep (batchInstallNum light hPend first))
        · cases pre2 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, _⟩ := hTailEq; simp [isTailCallStep] at hTail
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            exact ihNumI pre2' post (by simpa using hXs)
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
      obtain ⟨ihStrI, ihStrK, ihNumI, ihNumK⟩ := ih #[] (by simp) run
      have hCacheKeep : ∀ {fs : List FwFunction}, (∀ d ∈ fs, Rooted a.functions d) →
          ∀ d ∈ fs, Rooted b.functions d := by
        obtain ⟨_, st, _, _⟩ := cache_stage_marked (G := fun _ _ _ => False) (D := fun _ => False)
          (fun _ h => h.elim) second k
        exact fun hR d hd => st.roots d (hR d hd)
      refine ⟨?_, fun hR => ihStrK (hCacheKeep (batchRoot light first hR)),
        ?_, fun hR => ihNumK (hCacheKeep (batchRoot light first hR))⟩
      · intro pre post hEq hPre hImp hMk
        rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihStrK (hCacheKeep (batchInstallStr light hPend hPre first hImp hMk))
        · cases pre2 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hTailEq; cases hTailEq.1
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            have hPrePend : ∀ t ∈ pending, PreStringStep t := fun t ht =>
              hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
            have hImpA := applyPersistentPlan_keeps_import (stringSize_to_stringRead hDecl) light hPrePend hImp first
            have hImpB := preStringCommon_keeps_import (stringSize_to_stringRead hDecl)
              (by simp [ResidentLinker.commonSteps]) hImpA second
            have hMkB : (∃ g ∈ b.functions, g.name = ResidentNumeric.makeNaturalName) ∨
                .numericAvailable ∈ pre2' := by
              rcases hMk with hIn | hMemPre
              · exact .inl (applyStep_keeps_name rfl (batchKeepsMk light first hIn) second)
              · rcases List.mem_append.mp hMemPre with hInPend | hInRest
                · obtain ⟨p1, p2, hPendSplit⟩ := List.append_of_mem hInPend
                  have hR := batchInstallNum light hPendSplit first ResidentNumeric.makeNaturalFunction
                    (by simp [numericNaturalDeps])
                  obtain ⟨g, memG, sameG⟩ := hR.here
                  exact .inl (applyStep_keeps_name rfl ⟨g, memG, sameG.name⟩ second)
                · rcases List.mem_cons.mp hInRest with hEqS | hInPre2'
                  · cases hEqS
                  · exact .inr hInPre2'
            exact ihStrI pre2' post (by simpa using hXs)
              (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem .cacheSets ht))) hImpB hMkB
      · intro pre post hEq
        rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihNumK (hCacheKeep (batchInstallNum light hPend first))
        · cases pre2 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hTailEq; cases hTailEq.1
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            exact ihNumI pre2' post (by simpa using hXs)
    · have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
        simp [List.append_assoc]
      have lightPush : ∀ t ∈ pending.push s, isTailCallStep t = false := by
        intro t ht
        rcases Array.mem_push.mp ht with ht | rfl
        · exact light t ht
        · simpa using plain
      obtain ⟨ihStrI, ihStrK, ihNumI, ihNumK⟩ := ih (pending.push s) lightPush ok
      exact ⟨fun pre post hEq hPre hImp hMk => ihStrI pre post (hPush.trans hEq) hPre hImp hMk, ihStrK,
        fun pre post hEq => ihNumI pre post (hPush.trans hEq), ihNumK⟩

/-- **Compiled dependency shipping for `String.utf8ByteSize` and `String.length`:**
every helper in `stringSizeAll nm ++ numericNaturalDeps` is shipped intact (`Kept`)
in `art.linked.functions`. -/
theorem compiled_stringSize_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {nm : Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external nm)
    (hDecl : StringSizeDecl nm) :
    Kept art.linked.functions (stringSizeAll nm ++ numericNaturalDeps) := by
  have hImpPrep : HasExtImport nm (prepare art.source) := by
    have hIdx := compiled_prepared_external_import_index compiled srcAt key
    unfold FirTalos.findImportTarget? at hIdx
    obtain ⟨hLt, hAt, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hIdx
    have hDeclEq : (prepare art.source).imports[l].declaration? = some nm := eq_of_beq hAt
    have hKeyEq : (prepare art.source).imports[l].key = .external nm := by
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
  have hNePanic : nm ≠ ResidentPanicReport.panicFunction.name := by
    rcases hDecl with rfl | rfl <;> decide
  have hImpS : HasExtImport nm s :=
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
  have hSplitNum : (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      (ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
      .numericAvailable ::
      [.bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
       .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
       .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals,
       .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps,
      Array.toList_append]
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
  have hPlanned := planned_stringSize_rooted hDecl s.functions.size _ #[] (by simp) hSteps
  have hRootStr : ∀ u ∈ stringSizeAll nm, Rooted x.functions u :=
    hPlanned.1 _ _ (by simpa using hSplitStr) hPreAll hImpS (.inr (by simp))
  have hRootNum : ∀ u ∈ numericNaturalDeps, Rooted x.functions u :=
    hPlanned.2.2.1 _ _ (by simpa using hSplitNum)
  obtain ⟨ρ, moves, _⟩ := FirTalos.Linker.last_places hEnding
  intro u hu there
  have hRootU : Rooted x.functions u ∧ ReadHelperInvariants u := by
    rcases List.mem_append.mp hu with hS | hN
    · exact ⟨hRootStr u hS, stringSizeAll_invariants hDecl u hS⟩
    · exact ⟨hRootNum u hN, numericNaturalDeps_invariants u hN⟩
  obtain ⟨hRU, hInv⟩ := hRootU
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

/-! ## Section 3: General (allocating + OOM) Wasm execution runners -/

/-- `ResidentString.utf8ByteSizeFunction` parameterized over any `makeNatural` outcome
`(bOut, res)` with `0 < bOut.mem.pages` (covers both immediate and 1-limb allocated results). -/
theorem stringUtf8ByteSize_runs_any {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx lenIdx mkIdx : Nat} {b bOut : Store Unit}
    {addr : Word32} {len res : UInt32} {tail : List Wasm.Value}
    (hPagesOut : 0 < bOut.mem.pages)
    (same : Same ResidentString.utf8ByteSizeFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 len :: st))
    (hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 len :: st)
      (fun final values => final = bOut ∧ values = .i32 res :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = bOut ∧ values = .i32 res :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.utf8ByteSizeFunction []
      ResidentString.utf8ByteSizeFunction.body =
      .ok [.localGet 0, .call valIdx, .localGet 0, .call lenIdx, .localSet 1,
           .localGet 1, .const 0, .call mkIdx,
           .localSet 2, .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 3, .store32 0,
           .localGet 4, .ret] := by
    have hBodyRaw : ResidentString.utf8ByteSizeFunction.body =
        [.localGet ResidentString.utf8ByteSizeFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.utf8ByteSizeFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.utf8ByteSizeFunction.locals[0]!.1,
         .localGet ResidentString.utf8ByteSizeFunction.locals[0]!.1,
         .i32Const .uint32 0,
         .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet ResidentString.utf8ByteSizeFunction.locals[1]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.utf8ByteSizeFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.utf8ByteSizeFunction.locals[1]!.1,
         .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tagged 0,
         .localSet ResidentString.utf8ByteSizeFunction.locals[3]!.1,
         .i32Const .uint32 0, .localGet ResidentString.utf8ByteSizeFunction.locals[2]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.utf8ByteSizeFunction.locals[3]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[2]!.1 = some 3 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[3]!.1 = some 4 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hL3,
      hValIdx, hLenIdx, hMkIdx, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 5 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw (hMkRuns [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  exact wp_retypeRaw_ret
    (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 len, .i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 2) (savedIdx := 3) (resIdx := 4)
    (val := res) (rest := functionTerminal sm actual)
    hPagesOut (by simp) (by simp) (by simp) (by decide) (by decide)
    (by simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1])

/-- OOM trap propagation through `ResidentString.utf8ByteSizeFunction`. -/
theorem stringUtf8ByteSize_oom_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx lenIdx mkIdx : Nat} {b bOom : Store Unit}
    {addr : Word32} {len : UInt32} {tail : List Wasm.Value}
    (hClosed : nMod.imports = [])
    (same : Same ResidentString.utf8ByteSizeFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 len :: st))
    (hMkOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod mkIdx b [.i32 0, .i32 len] {} = .Trap bOom "unreachable")
    (found : nMod.funcs[fnIdx]? = some adapted) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail) {} =
        .Trap bOom "unreachable" := by
  have hBodySpec : FirTalos.instructions sm ResidentString.utf8ByteSizeFunction []
      ResidentString.utf8ByteSizeFunction.body =
      .ok [.localGet 0, .call valIdx, .localGet 0, .call lenIdx, .localSet 1,
           .localGet 1, .const 0, .call mkIdx,
           .localSet 2, .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 3, .store32 0,
           .localGet 4, .ret] := by
    have hBodyRaw : ResidentString.utf8ByteSizeFunction.body =
        [.localGet ResidentString.utf8ByteSizeFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.utf8ByteSizeFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.utf8ByteSizeFunction.locals[0]!.1,
         .localGet ResidentString.utf8ByteSizeFunction.locals[0]!.1,
         .i32Const .uint32 0,
         .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet ResidentString.utf8ByteSizeFunction.locals[1]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.utf8ByteSizeFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.utf8ByteSizeFunction.locals[1]!.1,
         .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tagged 0,
         .localSet ResidentString.utf8ByteSizeFunction.locals[3]!.1,
         .i32Const .uint32 0, .localGet ResidentString.utf8ByteSizeFunction.locals[2]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.utf8ByteSizeFunction.locals[3]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[2]!.1 = some 3 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[3]!.1 = some 4 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hL3,
      hValIdx, hLenIdx, hMkIdx, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, _, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  refine run_trap_of_wp_closed hClosed found ?_
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 5 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, Wasm.wp_const_cons]
  exact wp_call_trap hMkOom rfl

/-- `ResidentString.makeNatural32Function` parameterized over any `makeNatural` outcome
`(bOut, res)` with `0 < bOut.mem.pages`. -/
theorem stringMakeNatural32_runs_any {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx mkIdx : Nat}
    {b bOut : Store Unit} {val res : UInt32} {tail : List Wasm.Value}
    (hPagesOut : 0 < bOut.mem.pages)
    (same : Same ResidentString.makeNatural32Function actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 val :: st)
      (fun final values => final = bOut ∧ values = .i32 res :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 val :: tail)
      (fun final values => final = bOut ∧ values = .i32 res :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.makeNatural32Function []
      ResidentString.makeNatural32Function.body =
      .ok [.localGet 0, .const 0, .call mkIdx, .localSet 1,
           .const 0, .load32 0, .localSet 2,
           .const 0, .localGet 1, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .localGet 3, .ret] := by
    have hBodyRaw : ResidentString.makeNatural32Function.body =
        [.localGet ResidentString.makeNatural32Function.params[0]!.1,
         .i32Const .uint32 0,
         .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet ResidentString.makeNatural32Function.locals[0]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.makeNatural32Function.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.makeNatural32Function.locals[0]!.1,
         .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tobject 0,
         .localSet ResidentString.makeNatural32Function.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.makeNatural32Function.locals[1]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.makeNatural32Function.locals[2]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.locals[2]!.1 = some 3 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hMkIdx,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_const_cons]
  apply Wasm.wp_call_tw (hMkRuns [])
  rintro b' _ ⟨hBEq, rfl⟩; rw [hBEq]
  exact wp_retypeRaw_ret (locals := ⟨[.i32 val], [.i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 1) (savedIdx := 2) (resIdx := 3) (val := res)
    (rest := functionTerminal sm actual) hPagesOut
    (by simp) (by simp) (by simp) (by decide) (by decide)
    (by simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1])

/-- OOM trap propagation through `ResidentString.makeNatural32Function`. -/
theorem stringMakeNatural32_oom_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx mkIdx : Nat}
    {b bOom : Store Unit} {val : UInt32} {tail : List Wasm.Value}
    (hClosed : nMod.imports = [])
    (same : Same ResidentString.makeNatural32Function actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hMkOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod mkIdx b [.i32 0, .i32 val] {} = .Trap bOom "unreachable")
    (found : nMod.funcs[fnIdx]? = some adapted) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod fnIdx b (.i32 val :: tail) {} = .Trap bOom "unreachable" := by
  have hBodySpec : FirTalos.instructions sm ResidentString.makeNatural32Function []
      ResidentString.makeNatural32Function.body =
      .ok [.localGet 0, .const 0, .call mkIdx, .localSet 1,
           .const 0, .load32 0, .localSet 2,
           .const 0, .localGet 1, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .localGet 3, .ret] := by
    have hBodyRaw : ResidentString.makeNatural32Function.body =
        [.localGet ResidentString.makeNatural32Function.params[0]!.1,
         .i32Const .uint32 0,
         .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet ResidentString.makeNatural32Function.locals[0]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.makeNatural32Function.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.makeNatural32Function.locals[0]!.1,
         .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tobject 0,
         .localSet ResidentString.makeNatural32Function.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.makeNatural32Function.locals[1]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.makeNatural32Function.locals[2]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList) ResidentString.makeNatural32Function.locals[2]!.1 = some 3 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hMkIdx,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, _, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  refine run_trap_of_wp_closed hClosed found ?_
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_const_cons]
  exact wp_call_trap hMkOom rfl

/-- `ResidentString.lengthFunction` parameterized over any `makeNatural32` outcome `(bOut, res)`. -/
theorem stringInternalLength_runs_any {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx lenIdx cntIdx mk32Idx : Nat} {b bOut : Store Unit}
    {addr : Word32} {byteLen charLen res : UInt32} {tail : List Wasm.Value}
    (same : Same ResidentString.lengthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCntIdx : FirTalos.callIndex? sm (.declaration ResidentString.countLeadingName) = some cntIdx)
    (hMk32Idx : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mk32Idx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 byteLen :: st))
    (hCntRuns : ∀ st, TerminatesWith {} nMod cntIdx b
      (.i32 byteLen :: .i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 charLen :: st))
    (hMk32Runs : ∀ st, TerminatesWith {} nMod mk32Idx b (.i32 charLen :: st)
      (fun final values => final = bOut ∧ values = .i32 res :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = bOut ∧ values = .i32 res :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.lengthFunction []
      ResidentString.lengthFunction.body =
      .ok [.localGet 0, .call valIdx, .localGet 0, .call lenIdx, .localSet 4,
           .localGet 0, .const (UInt32.ofNat headerBytes), .add,
           .localGet 4, .call cntIdx, .call mk32Idx, .ret] := by
    have hBodyRaw : ResidentString.lengthFunction.body =
        [.localGet ResidentString.lengthFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.lengthFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.lengthFunction.locals[3]!.1,
         .localGet ResidentString.lengthFunction.params[0]!.1,
         .i32Const .uint32 (UInt32.ofNat headerBytes), .i32Add,
         .localGet ResidentString.lengthFunction.locals[3]!.1,
         .call (.declaration ResidentString.countLeadingName),
         .call (.declaration ResidentString.makeNatural32Name), .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.lengthFunction.params.toList ++ ResidentString.lengthFunction.locals.toList) ResidentString.lengthFunction.params[0]!.1 = some 0 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.lengthFunction.params.toList ++ ResidentString.lengthFunction.locals.toList) ResidentString.lengthFunction.locals[3]!.1 = some 4 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL3,
      hValIdx, hLenIdx, hCntIdx, hMk32Idx, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((4 : Nat) < 1) by decide, show (4 : Nat) < 5 by decide, ↓reduceIte,
    show (4 : Nat) - 1 = 3 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Nat.zero_lt_one, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_add_cons]
  apply Wasm.wp_call_tw (hCntRuns [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  apply Wasm.wp_call_tw (hMk32Runs [])
  rintro b4 _ ⟨hB4, rfl⟩; rw [hB4]
  simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
    hParams1, hResults1]

/-- OOM trap propagation through `ResidentString.lengthFunction`. -/
theorem stringInternalLength_oom_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx lenIdx cntIdx mk32Idx : Nat} {b bOom : Store Unit}
    {addr : Word32} {byteLen charLen : UInt32} {tail : List Wasm.Value}
    (hClosed : nMod.imports = [])
    (same : Same ResidentString.lengthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCntIdx : FirTalos.callIndex? sm (.declaration ResidentString.countLeadingName) = some cntIdx)
    (hMk32Idx : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mk32Idx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 byteLen :: st))
    (hCntRuns : ∀ st, TerminatesWith {} nMod cntIdx b
      (.i32 byteLen :: .i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 charLen :: st))
    (hMk32Oom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod mk32Idx b [.i32 charLen] {} = .Trap bOom "unreachable")
    (found : nMod.funcs[fnIdx]? = some adapted) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail) {} =
        .Trap bOom "unreachable" := by
  have hBodySpec : FirTalos.instructions sm ResidentString.lengthFunction []
      ResidentString.lengthFunction.body =
      .ok [.localGet 0, .call valIdx, .localGet 0, .call lenIdx, .localSet 4,
           .localGet 0, .const (UInt32.ofNat headerBytes), .add,
           .localGet 4, .call cntIdx, .call mk32Idx, .ret] := by
    have hBodyRaw : ResidentString.lengthFunction.body =
        [.localGet ResidentString.lengthFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.lengthFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.lengthFunction.locals[3]!.1,
         .localGet ResidentString.lengthFunction.params[0]!.1,
         .i32Const .uint32 (UInt32.ofNat headerBytes), .i32Add,
         .localGet ResidentString.lengthFunction.locals[3]!.1,
         .call (.declaration ResidentString.countLeadingName),
         .call (.declaration ResidentString.makeNatural32Name), .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.lengthFunction.params.toList ++ ResidentString.lengthFunction.locals.toList) ResidentString.lengthFunction.params[0]!.1 = some 0 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.lengthFunction.params.toList ++ ResidentString.lengthFunction.locals.toList) ResidentString.lengthFunction.locals[3]!.1 = some 4 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL3,
      hValIdx, hLenIdx, hCntIdx, hMk32Idx, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, _, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  refine run_trap_of_wp_closed hClosed found ?_
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((4 : Nat) < 1) by decide, show (4 : Nat) < 5 by decide, ↓reduceIte,
    show (4 : Nat) - 1 = 3 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Nat.zero_lt_one, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_add_cons]
  apply Wasm.wp_call_tw (hCntRuns [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  exact wp_call_trap hMk32Oom rfl

/-- `ResidentString.publicLengthFunction` parameterized over any `String.Internal.length`
outcome `(bOut, res)` with `0 < bOut.mem.pages`. -/
theorem stringLength_runs_any {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx intLenIdx : Nat} {b bOut : Store Unit} {addr : Word32} {res : UInt32}
    {tail : List Wasm.Value}
    (hPagesOut : 0 < bOut.mem.pages)
    (same : Same ResidentString.publicLengthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hIntIdx : FirTalos.callIndex? sm
      (.declaration (ResidentString.externalName `String.Internal.length)) = some intLenIdx)
    (hIntRuns : ∀ st, TerminatesWith {} nMod intLenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = bOut ∧ values = .i32 res :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = bOut ∧ values = .i32 res :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.publicLengthFunction []
      ResidentString.publicLengthFunction.body =
      .ok [.localGet 0, .call intLenIdx,
           .localSet 1, .const 0, .load32 0, .localSet 2,
           .const 0, .localGet 1, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .localGet 3, .ret] := by
    have hBodyRaw : ResidentString.publicLengthFunction.body =
        [.localGet ResidentString.publicLengthFunction.params[0]!.1,
         .call (.declaration (ResidentString.externalName `String.Internal.length)),
         .localSet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Store .tobject 0,
         .i32Const .uint32 0, .i32Load .tagged 0,
         .localSet ResidentString.publicLengthFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.publicLengthFunction.locals[2]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[2]!.1 = some 3 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hIntIdx,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hIntRuns [])
  rintro b' _ ⟨hBEq, rfl⟩; rw [hBEq]
  exact wp_retypeRaw_ret
    (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 1) (savedIdx := 2) (resIdx := 3)
    (val := res) (rest := functionTerminal sm actual)
    hPagesOut (by simp) (by simp) (by simp) (by decide) (by decide)
    (by simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1])

/-- OOM trap propagation through `ResidentString.publicLengthFunction`. -/
theorem stringLength_oom_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx intLenIdx : Nat} {b bOom : Store Unit} {addr : Word32}
    {tail : List Wasm.Value}
    (hClosed : nMod.imports = [])
    (same : Same ResidentString.publicLengthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hIntIdx : FirTalos.callIndex? sm
      (.declaration (ResidentString.externalName `String.Internal.length)) = some intLenIdx)
    (hIntOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod intLenIdx b [.i32 (UInt32.ofNat addr.value)] {} = .Trap bOom "unreachable")
    (found : nMod.funcs[fnIdx]? = some adapted) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail) {} =
        .Trap bOom "unreachable" := by
  have hBodySpec : FirTalos.instructions sm ResidentString.publicLengthFunction []
      ResidentString.publicLengthFunction.body =
      .ok [.localGet 0, .call intLenIdx,
           .localSet 1, .const 0, .load32 0, .localSet 2,
           .const 0, .localGet 1, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .localGet 3, .ret] := by
    have hBodyRaw : ResidentString.publicLengthFunction.body =
        [.localGet ResidentString.publicLengthFunction.params[0]!.1,
         .call (.declaration (ResidentString.externalName `String.Internal.length)),
         .localSet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Store .tobject 0,
         .i32Const .uint32 0, .i32Load .tagged 0,
         .localSet ResidentString.publicLengthFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.publicLengthFunction.locals[2]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[2]!.1 = some 3 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hIntIdx,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, _, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  refine run_trap_of_wp_closed hClosed found ?_
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  exact wp_call_trap hIntOom rfl

/-! ## Section 4: Host bridges and `Operates` over `tableHostIn` -/

private theorem allocateIn_cursor_of_spec {bytes : Nat}
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {writeMem : Wasm.Mem → UInt32 → Wasm.Mem}
    (spec : ObjectWriteSpec bytes op writeMem)
    {s s' : MemoryState} {blocks blocks' : ReleasedBlockIndex} {word : Word32}
    (frontier : s.FrontierInvariant)
    (hInitFit : MemoryState.initial.heapCursor + bytes ≤ UInt32.size)
    (none_ : blocks.takeExact bytes = none)
    (done : allocateIn op blocks s = .ok (s', blocks', word)) :
    s'.heapCursor = s.heapCursor + bytes := by
  unfold allocateIn at done
  obtain ⟨t0, hInit, hCur0, _⟩ := spec.alloc_ok MemoryState.initial
    MemoryState.initial_frontierInvariant (Nat.le_refl _) hInitFit
  rw [hInit] at done
  dsimp only at done
  have hDiff : t0.heapCursor - MemoryState.initial.heapCursor = bytes := by
    rw [hCur0]; omega
  rw [hDiff, none_] at done
  cases hOp : op s with
  | error _ => simp [hOp, Except.map] at done
  | ok pair =>
    obtain ⟨state, addr⟩ := pair
    simp only [hOp, Except.map, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, _, rfl⟩ := done
    exact spec.cursor s frontier hOp

private theorem externalFn_trap_exhausted_decomp {tgt : TargetOracle} {op : ExternalOperation}
    {rKind : AbiKind} {a a' : Store Host} {args : List Wasm.Value} {msg : String}
    (pinned : a.host.externals = hostedServices.externals tgt)
    (ordinary : op.isPanicCore = false)
    (trapped : (externalFn op rKind).invoke a args = .Trap a' msg)
    (hEx : HostedExhausted a') :
    ∃ (lanes : List LaneValue) (e : ExhaustionWitness),
      decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes ∧
      tgt op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .exhausted e := by
  change externalStep op rKind a args = .Trap a' msg at trapped
  unfold externalStep at trapped
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error f =>
      rw [hDec] at trapped; cases trapped
      rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩
      · exact absurd (Option.some.inj hFail) (decodePhysicalLanes_error_not_runtime hDec _)
      · exact absurd (Option.some.inj hFail) (decodePhysicalLanes_error_not_runtime hDec _)
  | ok lanes =>
      rw [hDec] at trapped
      dsimp only at trapped
      cases hInv : a.host.externals.invoke (concreteExternalRequest op rKind lanes.toArray)
          a.host.runtime with
      | ok pair =>
          rw [hInv] at trapped
          cases hEqTy : pair.2.valueType == rKind.valueType with
          | true => simp [hEqTy] at trapped
          | false =>
              simp only [hEqTy, Bool.false_eq_true, ↓reduceIte] at trapped
              cases trapped
              rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩ <;> cases hFail
      | error err =>
          rw [hInv] at trapped; cases trapped
          unfold ConcreteExternalImpl.invoke at hInv
          cases hCall : a.host.externals.call (concreteExternalRequest op rKind lanes.toArray)
              a.host.runtime with
          | ok _ => simp [hCall, Bind.bind, Except.bind, pure, Except.pure] at hInv
          | error callErr =>
              simp only [hCall, Bind.bind, Except.bind, Except.error.injEq] at hInv
              subst callErr
              rw [pinned] at hCall
              simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
                ↓reduceIte, ExternalOracleReply] at hCall
              cases hTgt : tgt op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                  a.host.runtime.heap a.host.runtime.world with
              | ok _ _ _ _ => rw [hTgt] at hCall; cases hCall
              | refuse _ =>
                  rw [hTgt] at hCall; cases hCall
                  rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩ <;>
                    simp [ConcreteError.toTrap] at hFail
              | panic _ =>
                  rw [hTgt] at hCall; cases hCall
                  rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩ <;>
                    simp [ConcreteError.toTrap] at hFail
              | exhausted e => exact ⟨lanes, e, rfl, hTgt⟩

private theorem leafHostIn_decomp {m : Spec.Module} {table : Name → List Content → Option Content}
    {f : Name} {args : Array ConcreteValue} {s : MemoryState} {w : Nat}
    (hNotRefuse : ∀ r, leafHostIn m table f args s w ≠ .refuse r) :
    ∃ d cArgs cRes,
      m.program.findDecl? f = some d ∧
      allLentAt d.params args = true ∧
      (m.metaOf f).resultMode = .owned ∧
      contentsAt s d.params args = some cArgs ∧
      table f cArgs = some cRes ∧
      answerable cRes = true ∧
      (ImpureType.ofExpr? d.type).any (hasType cRes) = true ∧
      leafHostIn m table f args s w = answerIn s w cRes := by
  unfold leafHostIn at hNotRefuse ⊢
  cases hFind : m.program.findDecl? f with
  | none => exact absurd (by simp [hFind]) (hNotRefuse "undeclared primitive")
  | some d =>
    simp only [hFind] at hNotRefuse ⊢
    cases hOwn : (allLentAt d.params args && (m.metaOf f).resultMode == .owned) with
    | false => exact absurd (by simp [hOwn]) (hNotRefuse "unsupported ownership")
    | true =>
      simp only [hOwn, ↓reduceIte] at hNotRefuse ⊢
      obtain ⟨hLent, hMode⟩ := Bool.and_eq_true_iff.mp hOwn
      have hModeEq : (m.metaOf f).resultMode = .owned := by
        cases hM : (m.metaOf f).resultMode
        · rfl
        · rw [hM] at hMode; cases hMode
      cases hC : contentsAt s d.params args with
      | none => exact absurd (by simp [hC]) (hNotRefuse "unsupported arguments")
      | some cArgs =>
        cases hT : table f cArgs with
        | none => exact absurd (by simp [hC, hT]) (hNotRefuse "unsupported arguments")
        | some cRes =>
          simp only [hC, hT, Option.bind_some] at hNotRefuse ⊢
          cases hAns : (answerable cRes && (ImpureType.ofExpr? d.type).any (hasType cRes)) with
          | false => exact absurd (by simp [hAns]) (hNotRefuse "unsupported result")
          | true =>
            obtain ⟨hA1, hA2⟩ := Bool.and_eq_true_iff.mp hAns
            exact ⟨d, cArgs, cRes, rfl, hLent, hModeEq, hC, hT, hA1, hA2, by simp⟩

private theorem string_from_typedCall_arg {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {lv : LaneValue} {v : Spec.Value .bits32} {str : String}
    (rel : HeapRel tables h s am)
    (alive : LiveValue h v)
    (valRel : SpecValueRel am (ConcreteValue.ofLaneValue lv) v)
    (hCont : content h v = some (.leaf (.string str))) :
    ∃ (addr : Word32) (loc : Spec.Location) (cell : Spec.HeapCell .bits32) (hdr : Header),
      lv = .word32 addr ∧
      v = .object (.heap loc) ∧
      am loc = some addr ∧
      h[loc]? = some cell ∧
      cell.live = true ∧
      cell.object = .string str ∧
      s.readLiveHeader addr = .ok hdr ∧
      SpecRcRel hdr cell ∧
      ObjectRel tables s am addr hdr cell := by
  cases v with
  | erased | scalar _ => cases hCont
  | object ov =>
    cases ov with
    | tagged _ _ => cases hCont
    | heap loc =>
      simp only [content] at hCont
      cases hAt : h[loc]? with
      | none => simp [hAt] at hCont
      | some cell =>
        have hLive : cell.live = true := by
          obtain ⟨c', hAt', hL'⟩ := alive loc rfl
          rw [hAt] at hAt'; cases hAt'; exact hL'
        simp only [hAt, Bind.bind, Option.bind, hLive, Bool.true_and] at hCont
        cases hLeaf : isLeaf cell.object with
        | false => rw [hLeaf] at hCont; cases hCont
        | true =>
          rw [hLeaf] at hCont
          simp only [↓reduceIte, Option.some.injEq, Content.leaf.injEq] at hCont
          cases lv with
          | word32 addr =>
            have hMap : am loc = some addr := by
              cases valRel
              assumption
            obtain ⟨addr', hMap', _, hdr, hRead, _, hRc, hObjRel⟩ := rel.live loc cell hAt hLive
            cases Option.some.inj (hMap.symm.trans hMap')
            exact ⟨addr, loc, cell, hdr, rfl, rfl, hMap, hAt, hLive, hCont, hRead, hRc, hObjRel⟩
          | word64 _ | float32Bits _ | float64Bits _ =>
            cases valRel

private theorem replaceRuntime_applyExternal_eq {a : Store Host}
    {req : ConcreteExternalRequest} {resLane : LaneValue}
    {s' : MemoryState} {rest : ReleasedBlockIndex} :
    let resp : ConcreteExternalResponse := {
      value := resLane
      heap := { s' with released := rest }
      world := a.host.runtime.world }
    let base := setHeap (clearFailure a) s' rest
    replaceRuntime a (a.host.runtime.applyExternalResponse req resp) =
      replaceRuntime base { base.host.runtime with
        trace := base.host.runtime.trace.push
          (req.event a.host.runtime.heap a.host.runtime.world resp.value resp.world) } :=
  rfl

private theorem replaceRuntime_applyExternal_still {a : Store Host}
    {req : ConcreteExternalRequest} {resLane : LaneValue} :
    let resp : ConcreteExternalResponse := {
      value := resLane
      heap := a.host.runtime.heap
      world := a.host.runtime.world }
    replaceRuntime a (a.host.runtime.applyExternalResponse req resp) =
      replaceRuntime a { a.host.runtime with
        trace := a.host.runtime.trace.push
          (req.event a.host.runtime.heap a.host.runtime.world resp.value resp.world) } :=
  rfl

private theorem hostedServices_observe_typedTarget_none {tgt : TargetOracle}
    {e : ConcreteExternalEvent} (ordinary : e.isPanicCore = false)
    {res : ConcreteValue} {mem' : MemoryState} {w' : Nat}
    (ok : tgt e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore e.worldBefore =
      .ok res mem' w' none) :
    hostedServices.observe tgt e = none := by
  simp [hostedServices, ordinary, ok]

private theorem u32_nat_high_zero {val : Nat} (hLt : val < UInt32.size) :
    ((UInt64.ofNat val) >>> (32 : UInt64)).toUInt32 = 0 ∧
    (UInt64.ofNat val).toUInt32 = UInt32.ofNat val := by
  have hLt64 : val < UInt64.size := by
    have : UInt32.size = 4294967296 := rfl
    have : UInt64.size = 18446744073709551616 := rfl
    omega
  constructor
  · apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
      UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow, UInt32.toNat_zero]
    have : val / 4294967296 = 0 := by unfold UInt32.size at hLt; omega
    simp [this]
  · apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64,
      UInt32.toNat_ofNat_of_lt' hLt]
    exact Nat.mod_eq_of_lt hLt

/-- Complete `Operates` proof for both `String.utf8ByteSize` and `String.length`
over `tableHostIn` (covering immediate `< 2^31`, reuse/bump allocation `≥ 2^31`,
and bounded/observing OOM in one proof). -/
theorem stringSizeOperates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ StringSizeTyped m n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringSizeDecl n ∧
        p = [.call (.declaration (stringSizeHelper n).name)] ∧ fs = [stringSizeHelper n])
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
  obtain ⟨_, e, hDecl, call, rfl⟩ := made
  cases e
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨kFn, adapted, atIndex, memK, eqK, hAdapt, hFunc⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved (stringSizeHelper nm) (by simp) ⟨kFn, memK, eqK⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move (stringSize_helper_invariants hDecl).still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨_, decl, attr, p0, found, ext, notPanic, ps, hB0, hRet⟩ := typed
  have hOrd := ordinaryExternalImport_of_tobject (l := l) site.program site.compiled site.imports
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
    name := nm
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
  -- Obtain allocator and all kept helper functions
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocFound⟩ :=
    decoded_func_of_mem site.bytes site.frontier.allocator
  have hAllocNotImp : nMod.imports[allocIdx]? = none := by rw [hClosed]; rfl
  have hAllocFound' : nMod.funcs[allocIdx - nMod.imports.length]? = some allocFn := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact hAllocFound
  have hKept := compiled_stringSize_kept_deps site.compiled srcAt key hDecl
  have hNotArr : isArrayRead nm = false := stringSize_not_arrayRead hDecl
  -- Helper: extract string + live header + `validate` / `byteLength` runners from `TypedCall`
  have extractString : ∀ {a : Store Host} {b : Store Unit} {args : List Wasm.Value}
      {lanes : List LaneValue},
      R a b →
      decodePhysicalLanes 0 extOp.signature.params.toList args = .ok lanes →
      TypedCall mod tables nm (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap →
      ∃ (str : String) (addr : Word32) (loc : Spec.Location) (cell : Spec.HeapCell .bits32)
        (hdr : Header) (tM : MemoryState) (hSpec : Spec.Heap .bits32) (am : AddrMap),
        args = [.i32 (UInt32.ofNat addr.value)] ∧
        ResidentMemoryRel tM b.mem ∧
        HeapRel tables hSpec tM am ∧
        CanonicalFrom 0 hSpec tM am ∧
        heapBase ≤ addr.value ∧
        hSpec[loc]? = some cell ∧ cell.live = true ∧ cell.object = .string str ∧
        am loc = some addr ∧ tM.readLiveHeader addr = .ok hdr ∧
        SpecRcRel hdr cell ∧
        ObjectRel tables tM am addr hdr cell ∧
        hdr.aux1.toNat = str.utf8ByteSize ∧
        str.utf8ByteSize < UInt32.size ∧
        addr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size ∧
        contentsAt a.host.runtime.heap decl.params (lanes.toArray.map ConcreteValue.ofLaneValue) =
          some [.leaf (.string str)] := by
    intro a b args lanes rel hDec hTC
    obtain ⟨qSpec, hSpec, am, hQName, hWf, hTypedQ, hLiveQ, hMemRel, hVals⟩ := hTC
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, hIoQ, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases Option.some.inj (found.symm.trans hFindWf)
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveQ mem) hBind hVals
    have hSzQ : qSpec.args.size = 1 := by
      have h := (Spec.RC.bindParams_typed hBind).1
      rw [hParamsWf, ps] at h
      simpa using h.symm
    obtain ⟨v0, hQArr⟩ : ∃ v0, qSpec.args = #[v0] := by
      cases hL : qSpec.args.toList with
      | nil => simp [Array.size_eq_length_toList, hL] at hSzQ
      | cons x l1 =>
        cases l1 with
        | nil => exact ⟨x, Array.toList_inj.mp (by simpa using hL)⟩
        | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSzQ
    have hPrivQ : qSpec.publicIO = false := by
      rw [← hIoQ, ← hQName]; exact site.program.priv nm decl found attr ext
    have hAdm0 : Spec.ArgType.admits hSpec v0 .string = true := by
      unfold Spec.Request.typed at hTypedQ
      rw [← hQName, hPrivQ, hQArr] at hTypedQ
      have hAT : Spec.argTypes .bits32 nm = some [.string] := by
        rcases hDecl with rfl | rfl <;> rfl
      rw [hAT] at hTypedQ
      simp only [Bool.false_or, Bool.and_eq_true] at hTypedQ
      have hAll := hTypedQ.1.2
      change ([Spec.ArgType.string].zip [v0]).all (fun (t, v) => t.admits hSpec v) = true at hAll
      simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true] at hAll
      exact hAll
    obtain ⟨loc0, c0, str, rfl, hCell0, hObj0⟩ :
        ∃ loc0 c0 str, v0 = .object (.heap loc0) ∧ hSpec[loc0]? = some c0 ∧ c0.object = .string str := by
      cases v0 with
      | object ov =>
        cases ov with
        | heap loc0 =>
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm0
          cases hC : hSpec[loc0]? with
          | none => rw [hC] at hAdm0; cases hAdm0
          | some c0 =>
            rw [hC] at hAdm0; dsimp only at hAdm0
            cases hO : c0.object with
            | string str => exact ⟨loc0, c0, str, rfl, hC, hO⟩
            | _ => rw [hO] at hAdm0; cases hAdm0
        | tagged _ _ => cases hAdm0
      | scalar _ | erased => cases hAdm0
    have hLanesLen : lanes.length = 1 := by
      have h := hVals.1; rw [hQArr] at h; simpa using h
    obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
      match lanes with
      | [l0] => exact ⟨l0, rfl⟩
      | [] | _ :: _ :: _ => simp at hLanesLen
    obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
    subst hArgsEq
    have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) (.object (.heap loc0)) := by
      have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
    have hAlive0 : LiveValue hSpec (.object (.heap loc0)) :=
      LiveArgs.value hLiveQ (by rw [hQArr]; simp)
    have hLive0 : c0.live = true := by
      obtain ⟨c', hAt', hL'⟩ := hAlive0 loc0 rfl
      rw [hCell0] at hAt'; cases hAt'; exact hL'
    have hCont0 : content hSpec (.object (.heap loc0)) = some (.leaf (.string str)) := by
      simp [content, hCell0, hObj0, hLive0, isLeaf]
    have hContAt : contentsAt a.host.runtime.heap decl.params
        ([l0].toArray.map ConcreteValue.ofLaneValue) = some [.leaf (.string str)] := by
      have h1 := hSameArgs.1
      rw [hParamsWf] at h1
      rw [h1]
      simp [contents, hQArr, hCont0]
    obtain ⟨tM, hMemT, hMirr⟩ := (store.reading.store rel).memory
    have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
    have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hMemRel.2.headers
    obtain ⟨addr, loc, cell, hdr, rfl, hLocEq, map, atC, liveC, objC, readT, rcC, objRel⟩ :=
      string_from_typedCall_arg hHeapT hAlive0 hVal0 hCont0
    have hGeBase : heapBase ≤ addr.value := by
      obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live loc cell atC liveC
      cases map.symm.trans m'
      have hFin : heapBase ≤ linkedReportFinish art.linked := by
        show heapBase ≤ linkedReportFinish art.linked; rw [site.frontier.finish]; decide
      have := hMirr.above readS; omega
    have hA0 : a0 = .i32 (UInt32.ofNat addr.value) := decodePhysicalLane_word32 hDec0
    subst hA0
    have hObjRel' := objRel
    simp only [ObjectRel, objC] at hObjRel'
    have hAux1 : hdr.aux1.toNat = str.utf8ByteSize := hObjRel'.2.2.1
    have hAllocBound := (MemoryState.PrefixExtension.readLiveHeader_facts tM addr hdr readT).2.2.2.2.2
    have hSzLe := hMemT.size_le
    have hNoWrap : addr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size := by
      have := hObjRel'.2.2.2.2.2.2.1; omega
    have hLenLt : str.utf8ByteSize < UInt32.size := by
      have hU : (stringUtf8Bytes str).length = str.utf8ByteSize := rfl
      have : headerBytes = 32 := rfl; omega
    exact ⟨str, addr, loc, cell, hdr, tM, hSpec, am, rfl, hMemT, hHeapT, hCanonT,
      hGeBase, atC, liveC, objC, map, readT, rcC, objRel, hAux1, hLenLt, hNoWrap, hContAt⟩
  -- Core case split on `nm = String.utf8ByteSize` vs `nm = String.length`
  rcases hDecl with rfl | rfl
  · -- Case 1: `String.utf8ByteSize`
    obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) same hAdapt (by decide)
    obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) same hAdapt (by decide)
    obtain ⟨mkIdx, hMkIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
    obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
      kept_func_at (f := ResidentString.validateFunction) site.bytes hKept
        (by simp [stringSizeAll, stringCompareDeps]) hValIdx
    obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
      kept_func_at (f := ResidentString.byteLengthFunction) site.bytes hKept
        (by simp [stringSizeAll, stringCompareDeps]) hLenIdx
    obtain ⟨acMk, adMk, sameMk, hAdaptMk, hFuncMk⟩ :=
      kept_func_at (f := ResidentNumeric.makeNaturalFunction) site.bytes hKept
        (by simp [numericNaturalDeps]) hMkIdx
    obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
    obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
      kept_func_at (f := ResidentString.expectedAllocationFunction) site.bytes hKept
        (by simp [stringSizeAll, stringCompareDeps]) hExpIdx
    obtain ⟨oneIdx, hOneIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.allocateOneLimbName) sameMk hAdaptMk (by decide)
    obtain ⟨acOne, adOne, sameOne, hAdaptOne, hFuncOne⟩ :=
      kept_func_at (f := ResidentNumeric.allocateOneLimbFunction) site.bytes hKept
        (by simp [numericNaturalDeps]) hOneIdx
    have hMkExact : FirTalos.function art.linked ResidentNumeric.makeNaturalFunction = .ok adMk :=
      makeNatural_adapt_of_same sameMk hAdaptMk
    have hOneExact : FirTalos.function art.linked ResidentNumeric.allocateOneLimbFunction = .ok adOne :=
      allocateOneLimb_adapt_of_same sameOne hAdaptOne
    refine operation_helper hClosed hEmitted hFunc at_ hEnvAt ?_ ?_
    · -- Returns branch
      intro a a' b args vs tail rel ran
      obtain ⟨wrapped, resource⟩ := hModeRet rel ran
      obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
        externalFn_return_decomp (store.pinned rel) hIsOrd wrapped
      have hTC : TypedCall mod tables ``String.utf8ByteSize
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
        by_contra hNot
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_right hNot] at hTgt
        cases hTgt
      have hHostOk : tableHostIn mod ``String.utf8ByteSize
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
          .ok res mem' w' ev := by
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_left hTC] at hTgt
        exact hTgt
      obtain ⟨str, addr, loc, cell, hdr, tM, hSpec, am, rfl, hMemT, hHeapT, hCanonT,
        hGeBase, atC, liveC, objC, map, readT, rcC, objRel, hAux1, hLenLt, _, hContAt⟩ :=
        extractString rel hDec hTC
      have hLeafOk : leafHostIn mod scalarTable ``String.utf8ByteSize
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
          .ok res mem' w' ev := by
        simpa [tableHostIn, hNotArr] using hHostOk
      obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
        leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafOk; cases hLeafOk)
      cases Option.some.inj (found.symm.trans hFind1)
      rw [hContAt] at hCA1; cases hCA1
      have hCResEq : cRes = Leaf.give str.utf8ByteSize := by
        change fn1 String.utf8ByteSize [.leaf (.string str)] = some cRes at hTbl1
        simp only [fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
        exact hTbl1.symm
      rw [hCResEq] at hAns1
      rw [hAns1] at hLeafOk
      have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
          TerminatesWith {} nMod expIdx b (.i32 n :: st)
            (fun final values => final = b ∧
              values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
        fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
      have hValRuns : ∀ st, TerminatesWith {} nMod valIdx b
          (.i32 (UInt32.ofNat addr.value) :: st)
          (fun final values => final = b ∧ values = st) :=
        fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
          rcC objRel sameVal hAdaptVal hExpIdx hExpRuns
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
      have hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b
          (.i32 (UInt32.ofNat addr.value) :: st)
          (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
        fun st => stringByteLength_runs hMemT sameLen hAdaptLen
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
      have hPages := zero_lt_pages_of_readLiveHeader hMemT readT
      by_cases hSmall : str.utf8ByteSize ≤ maxImmediatePayload
      · -- Subcase 1a: immediate `< 2^31`
        have hSmallT : str.utf8ByteSize ≤ WordSize.bits32.maxTaggedPayload := hSmall
        have hGiveImm : Leaf.give str.utf8ByteSize = .tagged str.utf8ByteSize hSmallT := by
          unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_left hSmallT
        rw [hGiveImm] at hLeafOk
        simp only [answerIn, answer, TargetReply.ok.injEq] at hLeafOk
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hLeafOk
        have hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 hdr.aux1 :: st)
            (fun final values => final = b ∧
              values = .i32 (UInt32.ofNat (2 * hdr.aux1.toNat + 1)) :: st) :=
          fun st => makeNaturalImmediate_of_same sameMk hAdaptMk
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk) (by rw [hAux1]; exact hSmall)
        have hRuns := stringUtf8ByteSize_runs_any (tail := tail) hPages same hAdapt
          hValIdx hLenIdx hMkIdx hValRuns hLenRuns hMkRuns
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
        have hPostRel : R a' b := by
          rw [hA', replaceRuntime_applyExternal_still]
          refine store.silent rel ?_
          exact hostedServices_observe_typedTarget_none hIsOrd hTgt
        refine .inl (terminatesWith_mono hRuns ?_)
        rintro final values ⟨rfl, rfl⟩
        refine ⟨?_, hPostRel⟩
        simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
          List.nil_append, ConcreteValue.toLaneValue, physicalOfLane, Word32.encodeImmediate,
          hAux1, Nat.mul_comm 2 str.utf8ByteSize]
      · -- Subcase 1b: allocating 1-limb Natural (`2^31 ≤ len < 2^32`)
        have hLarge : maxImmediatePayload < str.utf8ByteSize := Nat.lt_of_not_le hSmall
        have hGiveLeaf : Leaf.give str.utf8ByteSize = .leaf (.natural str.utf8ByteSize) := by
          unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_right hSmall
        rw [hGiveLeaf] at hLeafOk
        unfold answerIn Primitives.place at hLeafOk
        have hAllocLeafEq : (allocateLeaf · (.natural str.utf8ByteSize)) =
            (allocateNatural · str.utf8ByteSize) := rfl
        rw [hAllocLeafEq] at hLeafOk
        cases hHostAlloc : allocateIn (allocateNatural · str.utf8ByteSize)
            a.host.runtime.heap.released a.host.runtime.heap with
        | error _ =>
          rw [hHostAlloc] at hLeafOk
          dsimp only at hLeafOk; split at hLeafOk <;> cases hLeafOk
        | ok triple =>
          obtain ⟨sHost, restHost, addrHost⟩ := triple
          rw [hHostAlloc] at hLeafOk
          simp only [TargetReply.ok.injEq] at hLeafOk
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hLeafOk
          have hLt64 : str.utf8ByteSize < UInt64.size := by
            have : UInt32.size = 4294967296 := rfl
            have : UInt64.size = 18446744073709551616 := rfl; omega
          have hLimbs1 : (naturalLimbs str.utf8ByteSize).length = 1 :=
            (naturalLimbs_length_eq_one_iff str.utf8ByteSize).mpr hLt64
          have hBytes40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs str.utf8ByteSize).length) =
              headerBytes + naturalLimbBytes := by
            rw [hLimbs1]; rfl
          have hCountLt : (naturalLimbs str.utf8ByteSize).length < 536870908 := by omega
          rcases natural_allocBlock_dispatch store.allocating rel hAllocAdapt
              hAllocNotImp hAllocFound' hMem32 hLarge hCountLt with
            ⟨s', rest, addrOut, b1, hAllocIn, hAddrFit, hAddrIn, hPagesGe, _, _, _, _, hAllocRun, hRel1⟩ |
            ⟨hTakeNone, hOomCond, hAllocOom, _, hViewEq⟩
          · -- Target allocated in lockstep (reuse or bump)
            rw [hAllocIn] at hHostAlloc
            cases hHostAlloc
            have hAux1Eq : hdr.aux1 = UInt32.ofNat str.utf8ByteSize := by
              apply UInt32.toNat_inj.mp; rw [hAux1, UInt32.toNat_ofNat_of_lt' hLenLt]
            have hHiLo := u32_nat_high_zero hLenLt
            have hAddrNat : (UInt32.ofNat addrHost.value).toNat = addrHost.value :=
              UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addrHost.isLt)
            have hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 hdr.aux1 :: st)
                (fun final values =>
                  final = { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) str.utf8ByteSize } ∧
                  values = .i32 (UInt32.ofNat addrHost.value) :: st) := by
              intro st
              have hRun := makeNatural_oneLimb_runs (tail := st) hClosed hOneIdx hAllocCall
                hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
                (by simpa only [hBytes40] using hAllocRun)
                (by rw [hAddrNat]; rw [hBytes40] at hAddrFit; omega)
                (by rw [hAddrNat]; rw [hBytes40] at hAddrIn; exact hAddrIn)
              simpa only [hHiLo.1, hHiLo.2, hAux1Eq, List.cons_append, List.nil_append] using hRun
            have hPagesOut : 0 < ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) str.utf8ByteSize } : Store Unit).mem.pages := by
              rw [writeNaturalBytes_pages]; omega
            have hRuns := stringUtf8ByteSize_runs_any (tail := tail) hPagesOut same hAdapt
              hValIdx hLenIdx hMkIdx hValRuns hLenRuns hMkRuns
              (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
            have hPostRel : R a' { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) str.utf8ByteSize } := by
              rw [hA', replaceRuntime_applyExternal_eq]
              refine store.silent hRel1 ?_
              exact hostedServices_observe_typedTarget_none hIsOrd hTgt
            refine .inl (terminatesWith_mono hRuns ?_)
            rintro final values ⟨rfl, rfl⟩
            refine ⟨?_, hPostRel⟩
            simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
              List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
          · -- Target OOMed while host succeeded
            rcases resource with ⟨postCursor, cap⟩ | cutOom
            · exfalso
              have hSpecNat := bigNatural_objectWriteSpec hLarge (by omega) (by rw [hBytes40]; decide)
              have hCurEq : sHost.heapCursor = a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes) := by
                have h := allocateIn_cursor_of_spec hSpecNat (store.allocating.frontier rel)
                  (by rw [hBytes40]; decide) hTakeNone hHostAlloc
                simpa only [hBytes40] using h
              have hPostCur : a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes) < UInt32.size := by
                rw [← hCurEq]
                simpa [hA', replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using postCursor
              rw [hBytes40] at hOomCond
              rcases hOomCond with hTooWide | ⟨_, hTooPages⟩
              · omega
              · have hPB : pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes)) ≤ 65536 := by
                  unfold pagesFor wasmPageBytes
                  have : UInt32.size = 4294967296 := rfl; omega
                omega
            · right
              have hAux1Eq : hdr.aux1 = UInt32.ofNat str.utf8ByteSize := by
                apply UInt32.toNat_inj.mp; rw [hAux1, UInt32.toNat_ofNat_of_lt' hLenLt]
              have hHiLo := u32_nat_high_zero hLenLt
              have hMkOom : ∃ N, ∀ fuel ≥ N,
                  Wasm.run fuel nMod mkIdx b [.i32 0, .i32 hdr.aux1] {} =
                    .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
                have hO := makeNatural_oneLimb_oom_runs (tail := []) hClosed hOneIdx hAllocCall
                  hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
                  (by simpa only [hBytes40] using hAllocOom)
                simpa only [hHiLo.1, hHiLo.2, hAux1Eq, List.cons_append, List.nil_append] using hO
              obtain ⟨N, hN⟩ := stringUtf8ByteSize_oom_runs (tail := tail) hClosed same hAdapt
                hValIdx hLenIdx hMkIdx hValRuns hLenRuns hMkOom hFunc
              exact ⟨N, setFrontierStore b g ResidentAllocator.oomFrontierMark, "unreachable",
                hN N (Nat.le_refl _), cutOom, hViewEq⟩
    · -- Traps branch
      intro a a' b args tail msg rel trapped ended
      obtain ⟨wrapped, cutOom⟩ := hModeTrap rel trapped ended
      obtain ⟨lanes, eEx, hDec, hTgt⟩ :=
        externalFn_trap_exhausted_decomp (store.pinned rel) hIsOrd wrapped (store.exhausted a' ended)
      have hTC : TypedCall mod tables ``String.utf8ByteSize
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
        by_contra hNot
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_right hNot] at hTgt
        cases hTgt
      have hLeafEx : leafHostIn mod scalarTable ``String.utf8ByteSize
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
          .exhausted eEx := by
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_left hTC] at hTgt
        simpa [tableHostIn, hNotArr] using hTgt
      obtain ⟨str, addr, loc, cell, hdr, tM, hSpec, am, rfl, hMemT, hHeapT, hCanonT,
        hGeBase, atC, liveC, objC, map, readT, rcC, objRel, hAux1, hLenLt, _, hContAt⟩ :=
        extractString rel hDec hTC
      obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
        leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafEx; cases hLeafEx)
      cases Option.some.inj (found.symm.trans hFind1)
      rw [hContAt] at hCA1; cases hCA1
      have hCResEq : cRes = Leaf.give str.utf8ByteSize := by
        change fn1 String.utf8ByteSize [.leaf (.string str)] = some cRes at hTbl1
        simp only [fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
        exact hTbl1.symm
      rw [hCResEq] at hAns1
      rw [hAns1] at hLeafEx
      have hLarge : maxImmediatePayload < str.utf8ByteSize := by
        by_contra hNotLarge
        have hSm : str.utf8ByteSize ≤ WordSize.bits32.maxTaggedPayload := Nat.le_of_not_lt hNotLarge
        have hGiveImm : Leaf.give str.utf8ByteSize = .tagged str.utf8ByteSize hSm := by
          unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_left hSm
        rw [hGiveImm] at hLeafEx; cases hLeafEx
      have hGiveLeaf : Leaf.give str.utf8ByteSize = .leaf (.natural str.utf8ByteSize) := by
        unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_right (Nat.not_le.mpr hLarge)
      rw [hGiveLeaf] at hLeafEx
      unfold answerIn Primitives.place at hLeafEx
      have hAllocLeafEq : (allocateLeaf · (.natural str.utf8ByteSize)) =
          (allocateNatural · str.utf8ByteSize) := rfl
      rw [hAllocLeafEq] at hLeafEx
      have hHostErr : ∃ err, allocateIn (allocateNatural · str.utf8ByteSize)
          a.host.runtime.heap.released a.host.runtime.heap = .error err := by
        cases hA : allocateIn (allocateNatural · str.utf8ByteSize)
            a.host.runtime.heap.released a.host.runtime.heap with
        | ok _ => rw [hA] at hLeafEx; cases hLeafEx
        | error err => exact ⟨err, rfl⟩
      have hLt64 : str.utf8ByteSize < UInt64.size := by
        have : UInt32.size = 4294967296 := rfl
        have : UInt64.size = 18446744073709551616 := rfl; omega
      have hLimbs1 : (naturalLimbs str.utf8ByteSize).length = 1 :=
        (naturalLimbs_length_eq_one_iff str.utf8ByteSize).mpr hLt64
      have hBytes40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs str.utf8ByteSize).length) =
          headerBytes + naturalLimbBytes := by
        rw [hLimbs1]; rfl
      have hCountLt : (naturalLimbs str.utf8ByteSize).length < 536870908 := by omega
      rcases natural_allocBlock_dispatch store.allocating rel hAllocAdapt
          hAllocNotImp hAllocFound' hMem32 hLarge hCountLt with
        ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hAllocOom, _, hViewEq⟩
      · obtain ⟨err, hErr⟩ := hHostErr; rw [hErr] at hAllocIn; cases hAllocIn
      · have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
            TerminatesWith {} nMod expIdx b (.i32 n :: st)
              (fun final values => final = b ∧
                values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
          fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
        have hValRuns : ∀ st, TerminatesWith {} nMod valIdx b
            (.i32 (UInt32.ofNat addr.value) :: st)
            (fun final values => final = b ∧ values = st) :=
          fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
            rcC objRel sameVal hAdaptVal hExpIdx hExpRuns
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
        have hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b
            (.i32 (UInt32.ofNat addr.value) :: st)
            (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
          fun st => stringByteLength_runs hMemT sameLen hAdaptLen
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
        have hAux1Eq : hdr.aux1 = UInt32.ofNat str.utf8ByteSize := by
          apply UInt32.toNat_inj.mp; rw [hAux1, UInt32.toNat_ofNat_of_lt' hLenLt]
        have hHiLo := u32_nat_high_zero hLenLt
        have hMkOom : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel nMod mkIdx b [.i32 0, .i32 hdr.aux1] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          have hO := makeNatural_oneLimb_oom_runs (tail := []) hClosed hOneIdx hAllocCall
            hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
            (by simpa only [hBytes40] using hAllocOom)
          simpa only [hHiLo.1, hHiLo.2, hAux1Eq, List.cons_append, List.nil_append] using hO
        obtain ⟨N, hN⟩ := stringUtf8ByteSize_oom_runs (tail := tail) hClosed same hAdapt
          hValIdx hLenIdx hMkIdx hValRuns hLenRuns hMkOom hFunc
        exact ⟨N, setFrontierStore b g ResidentAllocator.oomFrontierMark, "unreachable",
          hN N (Nat.le_refl _), cutOom, hViewEq⟩
  · -- Case 2: `String.length`
    have hIntIn : containsDeclCall (ResidentString.externalName `String.Internal.length)
        ResidentString.publicLengthFunction.body = true := by
      change containsDeclCall (ResidentString.externalName `String.Internal.length)
        [.localGet ResidentString.publicLengthFunction.params[0]!.1,
         .call (.declaration (ResidentString.externalName `String.Internal.length)),
         .localSet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Store .tobject 0, .i32Const .uint32 0, .i32Load .tagged 0,
         .localSet ResidentString.publicLengthFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Store .uint32 0, .localGet ResidentString.publicLengthFunction.locals[2]!.1, .ret] = true
      simp [containsDeclCall, containsDeclCallOne]
    obtain ⟨intLenIdx, hIntLenIdx⟩ := callIndex_of_same_contains
      (callee := ResidentString.externalName `String.Internal.length) same hAdapt hIntIn
    obtain ⟨acInt, adInt, sameInt, hAdaptInt, hFuncInt⟩ :=
      kept_func_at (f := ResidentString.lengthFunction) site.bytes hKept
        (by simp [stringSizeAll]) hIntLenIdx
    obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) sameInt hAdaptInt (by decide)
    obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) sameInt hAdaptInt (by decide)
    obtain ⟨cntIdx, hCntIdx⟩ := callIndex_of_same_contains (callee := ResidentString.countLeadingName) sameInt hAdaptInt (by decide)
    obtain ⟨mk32Idx, hMk32Idx⟩ := callIndex_of_same_contains (callee := ResidentString.makeNatural32Name) sameInt hAdaptInt (by decide)
    obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
      kept_func_at (f := ResidentString.validateFunction) site.bytes hKept
        (by simp [stringSizeAll]) hValIdx
    obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
      kept_func_at (f := ResidentString.byteLengthFunction) site.bytes hKept
        (by simp [stringSizeAll]) hLenIdx
    obtain ⟨acCnt, adCnt, sameCnt, hAdaptCnt, hFuncCnt⟩ :=
      kept_func_at (f := ResidentString.countLeadingFunction) site.bytes hKept
        (by simp [stringSizeAll]) hCntIdx
    obtain ⟨acMk32, adMk32, sameMk32, hAdaptMk32, hFuncMk32⟩ :=
      kept_func_at (f := ResidentString.makeNatural32Function) site.bytes hKept
        (by simp [stringSizeAll]) hMk32Idx
    obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
    obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
      kept_func_at (f := ResidentString.expectedAllocationFunction) site.bytes hKept
        (by simp [stringSizeAll]) hExpIdx
    obtain ⟨mkIdx, hMkIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.makeNaturalName) sameMk32 hAdaptMk32 (by decide)
    obtain ⟨acMk, adMk, sameMk, hAdaptMk, hFuncMk⟩ :=
      kept_func_at (f := ResidentNumeric.makeNaturalFunction) site.bytes hKept
        (by simp [numericNaturalDeps]) hMkIdx
    obtain ⟨oneIdx, hOneIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.allocateOneLimbName) sameMk hAdaptMk (by decide)
    obtain ⟨acOne, adOne, sameOne, hAdaptOne, hFuncOne⟩ :=
      kept_func_at (f := ResidentNumeric.allocateOneLimbFunction) site.bytes hKept
        (by simp [numericNaturalDeps]) hOneIdx
    have hMkExact : FirTalos.function art.linked ResidentNumeric.makeNaturalFunction = .ok adMk :=
      makeNatural_adapt_of_same sameMk hAdaptMk
    have hOneExact : FirTalos.function art.linked ResidentNumeric.allocateOneLimbFunction = .ok adOne :=
      allocateOneLimb_adapt_of_same sameOne hAdaptOne
    refine operation_helper hClosed hEmitted hFunc at_ hEnvAt ?_ ?_
    · -- Returns branch
      intro a a' b args vs tail rel ran
      obtain ⟨wrapped, resource⟩ := hModeRet rel ran
      obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
        externalFn_return_decomp (store.pinned rel) hIsOrd wrapped
      have hTC : TypedCall mod tables ``String.length
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
        by_contra hNot
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_right hNot] at hTgt
        cases hTgt
      have hHostOk : tableHostIn mod ``String.length
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
          .ok res mem' w' ev := by
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_left hTC] at hTgt
        exact hTgt
      obtain ⟨str, addr, loc, cell, hdr, tM, hSpec, am, rfl, hMemT, hHeapT, hCanonT,
        hGeBase, atC, liveC, objC, map, readT, rcC, objRel, hAux1, hLenLt, hNoWrap, hContAt⟩ :=
        extractString rel hDec hTC
      have hLeafOk : leafHostIn mod scalarTable ``String.length
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
          .ok res mem' w' ev := by
        simpa [tableHostIn, hNotArr] using hHostOk
      obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
        leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafOk; cases hLeafOk)
      cases Option.some.inj (found.symm.trans hFind1)
      rw [hContAt] at hCA1; cases hCA1
      have hCResEq : cRes = Leaf.give str.length := by
        change fn1 String.length [.leaf (.string str)] = some cRes at hTbl1
        simp only [fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
        exact hTbl1.symm
      rw [hCResEq] at hAns1
      rw [hAns1] at hLeafOk
      have hObjRel' := objRel
      simp only [ObjectRel, objC] at hObjRel'
      have hCharLeByte : str.length ≤ (stringUtf8Bytes str).length := by
        rw [← utf8_countLeading_eq_length str]
        exact List.countP_le_length
      have hCharLt : str.length < UInt32.size := by
        have hU : (stringUtf8Bytes str).length = str.utf8ByteSize := rfl; omega
      have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
          TerminatesWith {} nMod expIdx b (.i32 n :: st)
            (fun final values => final = b ∧
              values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
        fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
      have hValRuns : ∀ st, TerminatesWith {} nMod valIdx b
          (.i32 (UInt32.ofNat addr.value) :: st)
          (fun final values => final = b ∧ values = st) :=
        fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
          rcC objRel sameVal hAdaptVal hExpIdx hExpRuns
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
      have hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b
          (.i32 (UInt32.ofNat addr.value) :: st)
          (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
        fun st => stringByteLength_runs hMemT sameLen hAdaptLen
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
      have hBytesLenEq : (stringUtf8Bytes str).length = str.utf8ByteSize := rfl
      have hAux1Eq : hdr.aux1 = UInt32.ofNat (stringUtf8Bytes str).length := by
        apply UInt32.toNat_inj.mp
        rw [hAux1, hBytesLenEq, UInt32.toNat_ofNat_of_lt' hLenLt]
      have hAddrPlusHdr : UInt32.ofNat headerBytes + UInt32.ofNat addr.value =
          UInt32.ofNat (addr.value + headerBytes) := by
        rw [← UInt32.ofNat_add, Nat.add_comm]
      have hCntRuns : ∀ st, TerminatesWith {} nMod cntIdx b
          (.i32 hdr.aux1 :: .i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) :: st)
          (fun final values => final = b ∧ values = .i32 (UInt32.ofNat str.length) :: st) := by
        intro st
        rw [hAux1Eq, hAddrPlusHdr]
        have hC := stringCountLeading_runs (tail := st) hMemT sameCnt hAdaptCnt
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncCnt)
          (by rw [hBytesLenEq]; exact hLenLt) hNoWrap hObjRel'.2.2.2.2.2.2.2
        rw [← utf8_countLeading_eq_length str]
        exact hC
      have hCharVal : (UInt32.ofNat str.length).toNat = str.length :=
        UInt32.toNat_ofNat_of_lt' hCharLt
      have hPages := zero_lt_pages_of_readLiveHeader hMemT readT
      by_cases hSmall : str.length ≤ maxImmediatePayload
      · -- Subcase 2a: immediate `< 2^31`
        have hSmallT : str.length ≤ WordSize.bits32.maxTaggedPayload := hSmall
        have hGiveImm : Leaf.give str.length = .tagged str.length hSmallT := by
          unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_left hSmallT
        rw [hGiveImm] at hLeafOk
        simp only [answerIn, answer, TargetReply.ok.injEq] at hLeafOk
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hLeafOk
        have hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b
            (.i32 0 :: .i32 (UInt32.ofNat str.length) :: st)
            (fun final values => final = b ∧
              values = .i32 (UInt32.ofNat (2 * str.length + 1)) :: st) := by
          intro st
          have h := makeNaturalImmediate_of_same (b := b) (tail := st) sameMk hAdaptMk
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk) (by rw [hCharVal]; exact hSmall)
          simpa only [hCharVal] using h
        have hMk32Runs : ∀ st, TerminatesWith {} nMod mk32Idx b
            (.i32 (UInt32.ofNat str.length) :: st)
            (fun final values => final = b ∧
              values = .i32 (UInt32.ofNat (2 * str.length + 1)) :: st) :=
          fun st => stringMakeNatural32_runs_any (tail := st) hPages sameMk32 hAdaptMk32 hMkIdx
            hMkRuns (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk32)
        have hIntRuns : ∀ st, TerminatesWith {} nMod intLenIdx b
            (.i32 (UInt32.ofNat addr.value) :: st)
            (fun final values => final = b ∧
              values = .i32 (UInt32.ofNat (2 * str.length + 1)) :: st) :=
          fun st => stringInternalLength_runs_any (tail := st) sameInt hAdaptInt
            hValIdx hLenIdx hCntIdx hMk32Idx hValRuns hLenRuns hCntRuns hMk32Runs
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncInt)
        have hRuns := stringLength_runs_any (tail := tail) hPages same hAdapt hIntLenIdx hIntRuns
          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
        have hPostRel : R a' b := by
          rw [hA', replaceRuntime_applyExternal_still]
          refine store.silent rel ?_
          exact hostedServices_observe_typedTarget_none hIsOrd hTgt
        refine .inl (terminatesWith_mono hRuns ?_)
        rintro final values ⟨rfl, rfl⟩
        refine ⟨?_, hPostRel⟩
        simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
          List.nil_append, ConcreteValue.toLaneValue, physicalOfLane, Word32.encodeImmediate,
          Nat.mul_comm 2 str.length]
      · -- Subcase 2b: allocating 1-limb Natural (`2^31 ≤ str.length < 2^32`)
        have hLarge : maxImmediatePayload < str.length := Nat.lt_of_not_le hSmall
        have hGiveLeaf : Leaf.give str.length = .leaf (.natural str.length) := by
          unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_right hSmall
        rw [hGiveLeaf] at hLeafOk
        unfold answerIn Primitives.place at hLeafOk
        have hAllocLeafEq : (allocateLeaf · (.natural str.length)) =
            (allocateNatural · str.length) := rfl
        rw [hAllocLeafEq] at hLeafOk
        cases hHostAlloc : allocateIn (allocateNatural · str.length)
            a.host.runtime.heap.released a.host.runtime.heap with
        | error _ =>
          rw [hHostAlloc] at hLeafOk
          dsimp only at hLeafOk; split at hLeafOk <;> cases hLeafOk
        | ok triple =>
          obtain ⟨sHost, restHost, addrHost⟩ := triple
          rw [hHostAlloc] at hLeafOk
          simp only [TargetReply.ok.injEq] at hLeafOk
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hLeafOk
          have hLt64 : str.length < UInt64.size := by
            have : UInt32.size = 4294967296 := rfl
            have : UInt64.size = 18446744073709551616 := rfl; omega
          have hLimbs1 : (naturalLimbs str.length).length = 1 :=
            (naturalLimbs_length_eq_one_iff str.length).mpr hLt64
          have hBytes40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs str.length).length) =
              headerBytes + naturalLimbBytes := by
            rw [hLimbs1]; rfl
          have hCountLt : (naturalLimbs str.length).length < 536870908 := by omega
          rcases natural_allocBlock_dispatch store.allocating rel hAllocAdapt
              hAllocNotImp hAllocFound' hMem32 hLarge hCountLt with
            ⟨s', rest, addrOut, b1, hAllocIn, hAddrFit, hAddrIn, hPagesGe, _, _, _, _, hAllocRun, hRel1⟩ |
            ⟨hTakeNone, hOomCond, hAllocOom, _, hViewEq⟩
          · -- Target allocated in lockstep (reuse or bump)
            rw [hAllocIn] at hHostAlloc
            cases hHostAlloc
            have hHiLo := u32_nat_high_zero hCharLt
            have hAddrNat : (UInt32.ofNat addrHost.value).toNat = addrHost.value :=
              UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addrHost.isLt)
            set bOut : Store Unit :=
              { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) str.length }
            have hPagesOut : 0 < bOut.mem.pages := by
              show 0 < (writeNaturalBytes b1.mem (UInt32.ofNat addrHost.value) str.length).pages
              rw [writeNaturalBytes_pages]; omega
            have hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b
                (.i32 0 :: .i32 (UInt32.ofNat str.length) :: st)
                (fun final values => final = bOut ∧ values = .i32 (UInt32.ofNat addrHost.value) :: st) := by
              intro st
              have hRun := makeNatural_oneLimb_runs (tail := st) hClosed hOneIdx hAllocCall
                hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
                (by simpa only [hBytes40] using hAllocRun)
                (by rw [hAddrNat]; rw [hBytes40] at hAddrFit; omega)
                (by rw [hAddrNat]; rw [hBytes40] at hAddrIn; exact hAddrIn)
              simpa only [hHiLo.1, hHiLo.2, List.cons_append, List.nil_append] using hRun
            have hMk32Runs : ∀ st, TerminatesWith {} nMod mk32Idx b
                (.i32 (UInt32.ofNat str.length) :: st)
                (fun final values => final = bOut ∧ values = .i32 (UInt32.ofNat addrHost.value) :: st) :=
              fun st => stringMakeNatural32_runs_any (tail := st) hPagesOut sameMk32 hAdaptMk32 hMkIdx
                hMkRuns (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk32)
            have hIntRuns : ∀ st, TerminatesWith {} nMod intLenIdx b
                (.i32 (UInt32.ofNat addr.value) :: st)
                (fun final values => final = bOut ∧ values = .i32 (UInt32.ofNat addrHost.value) :: st) :=
              fun st => stringInternalLength_runs_any (tail := st) sameInt hAdaptInt
                hValIdx hLenIdx hCntIdx hMk32Idx hValRuns hLenRuns hCntRuns hMk32Runs
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncInt)
            have hRuns := stringLength_runs_any (tail := tail) hPagesOut same hAdapt hIntLenIdx hIntRuns
              (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
            have hPostRel : R a' bOut := by
              rw [hA', replaceRuntime_applyExternal_eq]
              refine store.silent hRel1 ?_
              exact hostedServices_observe_typedTarget_none hIsOrd hTgt
            refine .inl (terminatesWith_mono hRuns ?_)
            rintro final values ⟨rfl, rfl⟩
            refine ⟨?_, hPostRel⟩
            simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
              List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
          · -- Target OOMed while host succeeded
            rcases resource with ⟨postCursor, cap⟩ | cutOom
            · exfalso
              have hSpecNat := bigNatural_objectWriteSpec hLarge (by omega) (by rw [hBytes40]; decide)
              have hCurEq : sHost.heapCursor = a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes) := by
                have h := allocateIn_cursor_of_spec hSpecNat (store.allocating.frontier rel)
                  (by rw [hBytes40]; decide) hTakeNone hHostAlloc
                simpa only [hBytes40] using h
              have hPostCur : a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes) < UInt32.size := by
                rw [← hCurEq]
                simpa [hA', replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using postCursor
              rw [hBytes40] at hOomCond
              rcases hOomCond with hTooWide | ⟨_, hTooPages⟩
              · omega
              · have hPB : pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes)) ≤ 65536 := by
                  unfold pagesFor wasmPageBytes
                  have : UInt32.size = 4294967296 := rfl; omega
                omega
            · right
              have hHiLo := u32_nat_high_zero hCharLt
              have hMkOom : ∃ N, ∀ fuel ≥ N,
                  Wasm.run fuel nMod mkIdx b [.i32 0, .i32 (UInt32.ofNat str.length)] {} =
                    .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
                have hO := makeNatural_oneLimb_oom_runs (tail := []) hClosed hOneIdx hAllocCall
                  hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
                  (by simpa only [hBytes40] using hAllocOom)
                simpa only [hHiLo.1, hHiLo.2, List.cons_append, List.nil_append] using hO
              have hMk32Oom := stringMakeNatural32_oom_runs (tail := []) hClosed sameMk32 hAdaptMk32
                hMkIdx hMkOom hFuncMk32
              have hIntOom := stringInternalLength_oom_runs (tail := []) hClosed sameInt hAdaptInt
                hValIdx hLenIdx hCntIdx hMk32Idx hValRuns hLenRuns hCntRuns hMk32Oom hFuncInt
              obtain ⟨N, hN⟩ := stringLength_oom_runs (tail := tail) hClosed same hAdapt
                hIntLenIdx hIntOom hFunc
              exact ⟨N, setFrontierStore b g ResidentAllocator.oomFrontierMark, "unreachable",
                hN N (Nat.le_refl _), cutOom, hViewEq⟩
    · -- Traps branch
      intro a a' b args tail msg rel trapped ended
      obtain ⟨wrapped, cutOom⟩ := hModeTrap rel trapped ended
      obtain ⟨lanes, eEx, hDec, hTgt⟩ :=
        externalFn_trap_exhausted_decomp (store.pinned rel) hIsOrd wrapped (store.exhausted a' ended)
      have hTC : TypedCall mod tables ``String.length
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
        by_contra hNot
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_right hNot] at hTgt
        cases hTgt
      have hLeafEx : leafHostIn mod scalarTable ``String.length
          (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
          .exhausted eEx := by
        dsimp only [extOp] at hTgt
        rw [typedTarget, ite_eq_left hTC] at hTgt
        simpa [tableHostIn, hNotArr] using hTgt
      obtain ⟨str, addr, loc, cell, hdr, tM, hSpec, am, rfl, hMemT, hHeapT, hCanonT,
        hGeBase, atC, liveC, objC, map, readT, rcC, objRel, hAux1, hLenLt, hNoWrap, hContAt⟩ :=
        extractString rel hDec hTC
      obtain ⟨d1, cArgs, cRes, hFind1, _, _, hCA1, hTbl1, _, _, hAns1⟩ :=
        leafHostIn_decomp (by intro r hEq; rw [hEq] at hLeafEx; cases hLeafEx)
      cases Option.some.inj (found.symm.trans hFind1)
      rw [hContAt] at hCA1; cases hCA1
      have hCResEq : cRes = Leaf.give str.length := by
        change fn1 String.length [.leaf (.string str)] = some cRes at hTbl1
        simp only [fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure, Option.some.injEq] at hTbl1
        exact hTbl1.symm
      rw [hCResEq] at hAns1
      rw [hAns1] at hLeafEx
      have hLarge : maxImmediatePayload < str.length := by
        by_contra hNotLarge
        have hSm : str.length ≤ WordSize.bits32.maxTaggedPayload := Nat.le_of_not_lt hNotLarge
        have hGiveImm : Leaf.give str.length = .tagged str.length hSm := by
          unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_left hSm
        rw [hGiveImm] at hLeafEx; cases hLeafEx
      have hGiveLeaf : Leaf.give str.length = .leaf (.natural str.length) := by
        unfold Leaf.give instLeafNat; dsimp only; exact dite_eq_right (Nat.not_le.mpr hLarge)
      rw [hGiveLeaf] at hLeafEx
      unfold answerIn Primitives.place at hLeafEx
      have hAllocLeafEq : (allocateLeaf · (.natural str.length)) =
          (allocateNatural · str.length) := rfl
      rw [hAllocLeafEq] at hLeafEx
      have hHostErr : ∃ err, allocateIn (allocateNatural · str.length)
          a.host.runtime.heap.released a.host.runtime.heap = .error err := by
        cases hA : allocateIn (allocateNatural · str.length)
            a.host.runtime.heap.released a.host.runtime.heap with
        | ok _ => rw [hA] at hLeafEx; cases hLeafEx
        | error err => exact ⟨err, rfl⟩
      have hObjRel' := objRel
      simp only [ObjectRel, objC] at hObjRel'
      have hCharLeByte : str.length ≤ (stringUtf8Bytes str).length := by
        rw [← utf8_countLeading_eq_length str]
        exact List.countP_le_length
      have hCharLt : str.length < UInt32.size := by
        have hU : (stringUtf8Bytes str).length = str.utf8ByteSize := rfl; omega
      have hLt64 : str.length < UInt64.size := by
        have : UInt32.size = 4294967296 := rfl
        have : UInt64.size = 18446744073709551616 := rfl; omega
      have hLimbs1 : (naturalLimbs str.length).length = 1 :=
        (naturalLimbs_length_eq_one_iff str.length).mpr hLt64
      have hBytes40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs str.length).length) =
          headerBytes + naturalLimbBytes := by
        rw [hLimbs1]; rfl
      have hCountLt : (naturalLimbs str.length).length < 536870908 := by omega
      rcases natural_allocBlock_dispatch store.allocating rel hAllocAdapt
          hAllocNotImp hAllocFound' hMem32 hLarge hCountLt with
        ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hAllocOom, _, hViewEq⟩
      · obtain ⟨err, hErr⟩ := hHostErr; rw [hErr] at hAllocIn; cases hAllocIn
      · have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
            TerminatesWith {} nMod expIdx b (.i32 n :: st)
              (fun final values => final = b ∧
                values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
          fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
        have hValRuns : ∀ st, TerminatesWith {} nMod valIdx b
            (.i32 (UInt32.ofNat addr.value) :: st)
            (fun final values => final = b ∧ values = st) :=
          fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
            rcC objRel sameVal hAdaptVal hExpIdx hExpRuns
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
        have hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b
            (.i32 (UInt32.ofNat addr.value) :: st)
            (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
          fun st => stringByteLength_runs hMemT sameLen hAdaptLen
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
        have hBytesLenEq : (stringUtf8Bytes str).length = str.utf8ByteSize := rfl
        have hAux1Eq : hdr.aux1 = UInt32.ofNat (stringUtf8Bytes str).length := by
          apply UInt32.toNat_inj.mp
          rw [hAux1, hBytesLenEq, UInt32.toNat_ofNat_of_lt' hLenLt]
        have hAddrPlusHdr : UInt32.ofNat headerBytes + UInt32.ofNat addr.value =
            UInt32.ofNat (addr.value + headerBytes) := by
          rw [← UInt32.ofNat_add, Nat.add_comm]
        have hCntRuns : ∀ st, TerminatesWith {} nMod cntIdx b
            (.i32 hdr.aux1 :: .i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) :: st)
            (fun final values => final = b ∧ values = .i32 (UInt32.ofNat str.length) :: st) := by
          intro st
          rw [hAux1Eq, hAddrPlusHdr]
          have hC := stringCountLeading_runs (tail := st) hMemT sameCnt hAdaptCnt
            (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncCnt)
            (by rw [hBytesLenEq]; exact hLenLt) hNoWrap hObjRel'.2.2.2.2.2.2.2
          rw [← utf8_countLeading_eq_length str]
          exact hC
        have hHiLo := u32_nat_high_zero hCharLt
        have hMkOom : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel nMod mkIdx b [.i32 0, .i32 (UInt32.ofNat str.length)] {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
          have hO := makeNatural_oneLimb_oom_runs (tail := []) hClosed hOneIdx hAllocCall
            hMkExact hFuncMk hOneExact hFuncOne hLarge hLt64
            (by simpa only [hBytes40] using hAllocOom)
          simpa only [hHiLo.1, hHiLo.2, List.cons_append, List.nil_append] using hO
        have hMk32Oom := stringMakeNatural32_oom_runs (tail := []) hClosed sameMk32 hAdaptMk32
          hMkIdx hMkOom hFuncMk32
        have hIntOom := stringInternalLength_oom_runs (tail := []) hClosed sameInt hAdaptInt
          hValIdx hLenIdx hCntIdx hMk32Idx hValRuns hLenRuns hCntRuns hMk32Oom hFuncInt
        obtain ⟨N, hN⟩ := stringLength_oom_runs (tail := tail) hClosed same hAdapt
          hIntLenIdx hIntOom hFunc
        exact ⟨N, setFrontierStore b g ResidentAllocator.oomFrontierMark, "unreachable",
          hN N (Nat.le_refl _), cutOom, hViewEq⟩

/-! ## Section 5: Complete `HelperEntry tablePrimitives tableHostIn` -/

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn`** for
`String.utf8ByteSize` and `String.length` (with `.tobject` return type and zero
argument conditions in `covers`). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ StringSizeTyped m n
  owns t := ∃ n, t = .declaration n ∧ StringSizeDecl n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.1⟩
  make _ t p fs := ∃ n, t = .declaration n ∧ StringSizeDecl n ∧
    p = [.call (.declaration (stringSizeHelper n).name)] ∧ fs = [stringSizeHelper n]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro _ _ ⟨_, eq, t⟩; cases eq; exact stringSize_not_flat t.1
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨n, _, hDecl, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact (stringSize_helper_invariants hDecl).free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro _ _ _ _ _ _ _ w prog ⟨_, eq, t⟩; cases eq; exact stringSize_served.total w prog t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ prog ⟨_, eq, t⟩; cases eq; exact stringSize_served.related prog t }
  installed := stringSizeInstalled
  operates := stringSizeOperates

end FirTalos.Linking.Joint.StringSize
