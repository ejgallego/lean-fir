import FirTalos.Binary.JointStringSize

/-!
# `Nat`-Indexed `ByteArray` / `String` Read Entries for the Joint Table (`tableHostIn`)

Closes the three `Nat`-indexed `stringTable` read externals on top of
`FirTalos.Binary.JointStringRead` and `FirTalos.Binary.JointStringSize`:

1. **`ByteArray.get`** (`byteArrayGetEntry : HelperEntry tablePrimitives tableHostIn`) —
   complete unconditional `HelperEntry` with **zero** argument conditions in `covers`.
   Uses `Spec.provedIndex ``ByteArray.get = true` + `Spec.inRange`, `Leaf Gone.read`
   (`5136fd94a`), and `MemRel true` (`Free.numbers` / `natural_admission`) to discharge
   `CanonicalOneLimbNaturals` / `CanonicalNatLiveCall` directly from `TypedCall`.
2. **`String.getUTF8Byte`** (`stringGetUTF8ByteEntry : HelperEntry tablePrimitives tableHostIn`) —
   complete unconditional `HelperEntry` with **zero** argument conditions in `covers`.
   Uses `Spec.provedIndex ``String.getUTF8Byte = true` + `Spec.inRange`, `Leaf Gone.read`,
   and `CanonicalNatLiveCall` from `TypedCall`.
3. **`entry : HelperEntry tablePrimitives tableHostIn`** — disjoint union of
   `byteArrayGetEntry` and `stringGetUTF8ByteEntry`.
4. **`String.decodeChar`** — complete `stringDecodeCharInstalled`,
   `compiled_stringDecodeChar_kept_deps`, `stringDecodeCharOperates` (against `tableHost`),
   `stringDecodeCharOperatesIn` (against `tableHostIn`), and mechanized counterexamples
   `stringDecodeChar_not_served_host` / `stringDecodeChar_not_served_hostIn` proving that
   `Served.total` genuinely fails because `Spec.provedIndex ``String.decodeChar = false`
   and `Spec.Request.typed` does not enforce `(s.toByteArray.utf8DecodeChar? i).isSome = true`
   (witnessed on the empty string `""` at byte index `0`).

## Scope note on `ByteArray.size`

`ByteArray.size` is intentionally left out of `entry` for now and tracked by
`bugs/FIR-BUG-wasm-none-string-bytearray-2gb-tagged-limit.md`:
- `ResidentByteArray.sizeFunctionFor` traps unmarked (`.unreachable`) when `size ≥ 2^31`
  instead of allocating a 1-limb `Natural` via `ResidentNumeric.makeNaturalName`, and
- `ResidentByteArray.internalizeSelected` checks exact signature equality against
  `results := #[.tagged]` rather than `kindsRefine` (`.tagged` refining `.tobject`).
Fixing `ResidentByteArray.sizeFunctionFor` and updating `ByteArray.size` over `tableHostIn`
is deferred to a dedicated follow-up after the current Joint Table landing.

Follows the Joint Table Team Rule: exports `HelperEntry tablePrimitives tableHostIn` without
adding any standalone per-family `MeetsContract` theorem.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArraySizeAndReads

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
open FirTalos.Binary.LinkerNatAddSubAlloc (naturalLimbs_length_eq_one_iff)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok linkModule_runs
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyStepsPlanned applyPersistentPlan isTailCallStep
  requiresMaterializedBodies helperTailCalls transform from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private content_of_admits_nat from FirTalos.Binary.NatDecisionContract
open private checkedValue_erased from FirTalos.Binary.JointStringRead
open private runtimeOpWithRewrites_keeps_import runtimeOp_keeps_import hasExtImport_of_decl_filter
  hasExtImport_of_runtime_filter hasExtImport_of_contains_filter not_contains_of_filter_subset
  scalarBox_keeps_import fixedWidthAvailable_keeps_import arraysTrustedAvailable_keeps_import
  Post.runtimeOpsUnchecked_of Post.mutBindings Post.cacheRewind_of Post.floatRt
  transform_ok mapError_ok from FirTalos.Binary.JointStringRead
open private calls_of_declCalls declCalls outsideOtherFamilies_of_check string_selected_slots
  not_contains_of_not_mem not_contains_filter from FirTalos.Binary.LinkerStringRead
open private installClosureApplicationGlobals validateInput validateOutput
  from Fir.Wasm.Emit.ResidentRuntime
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral

/-! ## Section 1: `CanonicalOneLimbNaturals` / `CanonicalNatLiveCall` from `MemRel true` and `TypedCall` -/

/-- Every live 1-limb heap `Natural` (`n < 2^64`) in a `MemRel true` heap satisfies
`CanonicalOneLimbNaturals`, directly from `Free.numbers` (`NumberShape`). -/
theorem canonicalOneLimbNaturals_of_memRel {tables : ClosureTables}
    {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    (mem : MemRel true tables h s am) :
    CanonicalOneLimbNaturals h s am := by
  intro l c a hdr n atC liveC objC hLt mapA readS
  have shape := mem.2.numbers l c a hdr atC liveC mapA readS
  simp only [objC, NumberShape] at shape
  obtain ⟨hBig, hAux1, _, hAux3, hAlloc⟩ := shape
  have hLen1 : (naturalLimbs n).length = 1 :=
    (naturalLimbs_length_eq_one_iff n).mpr (by simpa [UInt64.size] using hLt)
  rw [hLen1] at hAux1 hAlloc
  have hAux1Eq : hdr.aux1 = 1 := UInt32.toNat_inj.mp (by simpa using hAux1)
  exact ⟨hBig, hAux1Eq, hAux3, by simpa using hAlloc⟩

/-- Full `NaturalValidatorAdmission` for any live `.natural n` cell in `MemRel true`
above `heapBase`, via `Fir.Wasm.Concrete.SpecHeap.natural_admission`. -/
theorem naturalValidatorAdmission_of_memRel {tables : ClosureTables}
    {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    (mem : MemRel true tables h s am)
    {l : Spec.Location} {c : Spec.HeapCell .bits32} {a : Word32} {n : Nat}
    (atC : h[l]? = some c) (liveC : c.live = true) (mapA : am l = some a)
    (objC : c.object = .natural n) (hBase : heapBase ≤ a.value) :
    ∃ hdr, NaturalValidatorAdmission s a n hdr :=
  Fir.Wasm.Concrete.SpecHeap.natural_admission mem.heap mem.2 atC liveC mapA objC hBase

/-- Every `TypedCall` satisfies `CanonicalNatLiveCall` unconditionally (both `CanonicalFrom 0`
from `MemRel.2.headers` and `CanonicalOneLimbNaturals` from `MemRel.2.numbers`). -/
theorem canonicalNatLiveCall_of_typedCall {m : Spec.Module} {tables : ClosureTables}
    {n : Name} {args : Array ConcreteValue} {s : MemoryState}
    (h : TypedCall m tables n args s) :
    CanonicalNatLiveCall m tables n args s := by
  obtain ⟨q, hH, am, hEq, wf, _, live, mem, vals⟩ := h
  exact ⟨q, hH, am, hEq, wf, live, mem, mem.2.headers, canonicalOneLimbNaturals_of_memRel mem, vals⟩

/-- For any non-array-read private name, `typedTarget mod tables (tableHost mod)` agrees with
`canonicalNatLiveTarget mod tables (scalarExternalTarget mod)` at every call. -/
theorem scalarTarget_agrees_canonicalNatLive {mod : Spec.Module} {tables : ClosureTables} {n : Name}
    (hNotArr : isArrayRead n = false) (io : (mod.metaOf n).publicIO = false) :
    AgreesAt (canonicalNatLiveTarget mod tables (scalarExternalTarget mod))
      (typedTarget mod tables (tableHost mod)) n := by
  intro args s w
  by_cases h : TypedCall mod tables n args s
  · left
    have hC := canonicalNatLiveCall_of_typedCall h
    simp only [typedTarget, canonicalNatLiveTarget, h, hC, ↓reduceIte, tableHost, hNotArr,
      Bool.false_eq_true, scalarExternalTarget, withPublicHost, io]
  · right
    exact ⟨"no related typed arguments", by simp only [typedTarget, h, ↓reduceIte]⟩

/-- Any accepted compiled external declaration returning `.scalar .uint32` with
`Spec.isPanicCore n attr = false` yields `OrdinaryExternalImport hosted l n`. -/
theorem ordinaryExternalImport_of_uint32 {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact} {before : FwModule}
    {n : Name} {d : Spec.Decl} {attr : ExternAttrData} {l : Nat}
    (prog : ProgramFacts mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (warm : WarmImports art hosted before)
    (found : mod.program.findDecl? n = some d)
    (ext : d.value = .extern attr)
    (notPanic : Spec.isPanicCore n attr = false)
    (hRet : ImpureType.ofExpr? d.type = some (.scalar .uint32)) :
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
        have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type (.scalar .uint32) hRet
        have hArr : Fir.Wasm.resultKinds d.type = .ok #[.uint32] := by
          unfold Fir.Wasm.resultKinds
          rw [hAbi]; rfl
        have hEqR : s.signature.results = #[.uint32] := (Except.ok.inj (hArr.symm.trans hResKinds)).symm
        simp [hEqR]
      refine ⟨hResSz, fun ts hTs => ?_⟩
      cases Option.some.inj (hTs.symm.trans hMetaEq)
      simp only [meta_, dName]
      exact notPanic
  exact ⟨fun s hAt hKey => (hImp s hAt hKey).1, fun s ts hAt hKey hTs => (hImp s hAt hKey).2 ts hTs⟩

/-! ## Section 2: Numeric read prerequisites (`validateNatural`, `naturalLow`, `naturalHigh`) -/

/-- Numeric-family helpers installed unconditionally at `.numericAvailable` and used by
`ByteArray.get`, `String.getUTF8Byte`, and `String.decodeChar`. -/
def numericReadDeps : List FwFunction :=
  [ResidentNumeric.validateNaturalFunction,
   ResidentNumeric.naturalLowFunction,
   ResidentNumeric.naturalHighFunction]

private theorem numericReadDeps_invariants : ∀ f ∈ numericReadDeps, ReadHelperInvariants f := by
  intro f hf
  simp only [numericReadDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact numericValidate_invariants
  · exact numericLow_invariants
  · exact numericHigh_invariants

/-- `.numericAvailable` unconditionally installs all three `numericReadDeps` as `Rooted`
functions in `out.functions`. -/
private theorem numericAvailable_installs_readDeps {m out : FwModule}
    (ok : applyStep false .numericAvailable m = .ok out) :
    ∀ d ∈ numericReadDeps, Rooted out.functions d := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  have hPost :
      ResidentNumeric.validateNaturalFunction ∈ out.functions ∧
      ResidentNumeric.naturalLowFunction ∈ out.functions ∧
      ResidentNumeric.naturalHighFunction ∈ out.functions := by
    have hP : Post (fun o =>
        ResidentNumeric.validateNaturalFunction ∈ o.functions ∧
        ResidentNumeric.naturalLowFunction ∈ o.functions ∧
        ResidentNumeric.naturalHighFunction ∈ o.functions)
        (ResidentNumeric.internalizeAvailable m false) := by
      unfold ResidentNumeric.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.keep fun _ _ => ?_ | dsimp only
      refine ⟨
        Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions])),
        Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions])),
        Array.mem_append_left _ (Array.mem_append_right _ (by simp [ResidentNumeric.internalFunctions]))⟩
    exact hP out ok'
  obtain ⟨hVal, hLow, hHigh⟩ := hPost
  intro d hd
  simp only [numericReadDeps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨⟨_, hVal, .refl _⟩, numericValidate_invariants.settled,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h),
      numericValidate_invariants.helper, numericValidate_invariants.real⟩
  · exact ⟨⟨_, hLow, .refl _⟩, numericLow_invariants.settled,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h),
      numericLow_invariants.helper, numericLow_invariants.real⟩
  · exact ⟨⟨_, hHigh, .refl _⟩, numericHigh_invariants.settled,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h),
      numericHigh_invariants.helper, numericHigh_invariants.real⟩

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

/-- All three `numericReadDeps` names are present in `m.functions`. -/
def HasNumericReadNames (m : FwModule) : Prop :=
  (∃ g ∈ m.functions, g.name = ResidentNumeric.validateNaturalName) ∧
  (∃ g ∈ m.functions, g.name = ResidentNumeric.naturalLowName) ∧
  (∃ g ∈ m.functions, g.name = ResidentNumeric.naturalHighName)

/-- Step invariant: neither `.byteArraysAvailable` nor `.stringOperations` appears, and either
`HasNumericReadNames m` already holds or `.numericAvailable` precedes both
`.byteArraysTrustedAvailable` and `.stringOperationsAvailable`. -/
def NumericReadBeforeTarget : StepInv := fun _ ss m =>
  (∀ s ∈ ss, s ≠ .byteArraysAvailable ∧ s ≠ .stringOperations) ∧
  (HasNumericReadNames m ∨
   ∃ pre post, ss = pre ++ .numericAvailable :: post ∧
     .byteArraysTrustedAvailable ∉ pre ∧ .stringOperationsAvailable ∉ pre)

private theorem numericReadBeforeTarget_invariant (source : FwModule) :
    PlanInvariant (NumericReadBeforeTarget source) where
  probe {ss m} h := by
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨hV, hL, hH⟩ | hPend
    · left
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨g, memG, eqG⟩ := hV
        exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem memG), eqG⟩
      · obtain ⟨g, memG, eqG⟩ := hL
        exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem memG), eqG⟩
      · obtain ⟨g, memG, eqG⟩ := hH
        exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem memG), eqG⟩
    · exact .inr hPend
  step {s ss m out} light h ok := by
    refine ⟨fun t ht => h.1 t (List.mem_cons_of_mem s ht), ?_⟩
    rcases h.2 with ⟨hV, hL, hH⟩ | ⟨pre, post, hEq, hNoBA, hNoStr⟩
    · exact .inl ⟨applyStep_keeps_name light hV ok, applyStep_keeps_name light hL ok,
        applyStep_keeps_name light hH ok⟩
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        left
        have hR := numericAvailable_installs_readDeps ok
        have h1 := (hR ResidentNumeric.validateNaturalFunction (by simp [numericReadDeps])).here
        have h2 := (hR ResidentNumeric.naturalLowFunction (by simp [numericReadDeps])).here
        have h3 := (hR ResidentNumeric.naturalHighFunction (by simp [numericReadDeps])).here
        exact ⟨⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2.name⟩,
          ⟨h2.choose, h2.choose_spec.1, h2.choose_spec.2.name⟩,
          ⟨h3.choose, h3.choose_spec.1, h3.choose_spec.2.name⟩⟩
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact .inr ⟨pre', post, rfl,
          fun hm => hNoBA (List.mem_cons_of_mem _ hm),
          fun hm => hNoStr (List.mem_cons_of_mem _ hm)⟩
  tails {s ss m} k hTail h := by
    refine ⟨fun t ht => h.1 t (List.mem_cons_of_mem s ht), ?_⟩
    rcases h.2 with ⟨hV, hL, hH⟩ | ⟨pre, post, hEq, hNoBA, hNoStr⟩
    · left
      have liftName : ∀ {nm : Name}, (∃ g ∈ m.functions, g.name = nm) →
          ∃ g ∈ (helperTailCalls k m).functions, g.name = nm := by
        rintro nm ⟨g, memG, eqG⟩
        obtain ⟨idx, hLt, rfl⟩ := Array.mem_iff_getElem.mp memG
        refine ⟨(helperTailCalls k m).functions[idx]'(by simp [helperTailCalls, hLt]),
          Array.getElem_mem (by simp [helperTailCalls, hLt]), ?_⟩
        simp only [helperTailCalls, Array.getElem_mapIdx]
        split
        · exact eqG
        · unfold TailCall.rewriteFunction; split <;> exact eqG
      exact ⟨liftName hV, liftName hL, liftName hH⟩
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        obtain ⟨rfl, _⟩ := hEq
        simp [isTailCallStep] at hTail
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact .inr ⟨pre', post, rfl,
          fun hm => hNoBA (List.mem_cons_of_mem _ hm),
          fun hm => hNoStr (List.mem_cons_of_mem _ hm)⟩
  plan {xs ss m out} light h ok := by
    refine ⟨fun t ht => h.1 t (List.mem_append_right _ ht), ?_⟩
    rcases persistentPlan xs m out ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil, List.nil_append] at h
      exact h.2
    · rcases h.2 with ⟨hV, hL, hH⟩ | ⟨pre, post, hEq, hNoBA, hNoStr⟩
      · left
        have liftPlan : ∀ {d : FwFunction}, isHelper d.name = true →
            (∃ g ∈ m.functions, g.name = d.name) → ∃ g ∈ out.functions, g.name = d.name := by
          intro d hHelp ⟨g, memG, eqG⟩
          have hInP : ∃ g ∈ p.functions, g.name = d.name := by
            have track := steps_track (W := fun _ => False) xs.toList
              (fun t mem => ⟨light t (by simpa using mem), fun _ x => x.elim⟩) (probeModule m) p r.steps
            have hInProbe : { g with body := [] } ∈ (probeModule m).functions :=
              Array.mem_push_of_mem _ (Array.mem_map_of_mem memG)
            obtain ⟨g', memG', nameEq⟩ := track.names _ hInProbe
            exact ⟨g', memG', nameEq.trans eqG⟩
          exact plan_probed_helper_local r light hHelp hInP
        exact ⟨liftPlan numericValidate_invariants.helper hV,
          liftPlan numericLow_invariants.helper hL,
          liftPlan numericHigh_invariants.helper hH⟩
      · rcases splitList hEq with ⟨pre1, post1, hXs, _⟩ | ⟨pre2, rfl, hSs⟩
        · left
          have hRootP : ∀ d ∈ numericReadDeps, Rooted p.functions d := by
            have hStepNum : ∀ (steps : List ResidentLinker.Step)
                (_ : ∀ s ∈ steps, isTailCallStep s = false) {a b : FwModule},
                applySteps false steps a = .ok b →
                ∀ p1 p2, steps = p1 ++ .numericAvailable :: p2 →
                ∀ d ∈ numericReadDeps, Rooted b.functions d := by
              intro steps
              induction steps with
              | nil => intro _ _ _ _ p1 _ hE; cases p1 <;> simp at hE
              | cons s tl ih =>
                intro lS a b ok p1 p2 hE d hd
                rw [applySteps] at ok
                obtain ⟨mid, h1, h2⟩ := bind_ok ok
                have lTl : ∀ t ∈ tl, isTailCallStep t = false := fun t ht => lS t (List.mem_cons_of_mem s ht)
                cases p1 with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at hE
                  obtain ⟨rfl, rfl⟩ := hE
                  have hR := numericAvailable_installs_readDeps h1 d hd
                  have track := steps_track (W := fun _ => False) tl
                    (fun t mem => ⟨lTl t mem, fun _ x => x.elim⟩) mid b h2
                  exact hR.next track.stay track.names
                | cons q0 p1' =>
                  simp only [List.cons_append, List.cons.injEq] at hE
                  obtain ⟨rfl, rfl⟩ := hE
                  exact ih lTl h2 p1' p2 rfl d hd
            exact hStepNum xs.toList (fun s hs => light s (by simpa using hs)) r.steps pre1 post1 hXs
          have liftRoot : ∀ d ∈ numericReadDeps, ∃ g ∈ out.functions, g.name = d.name := fun d hd => by
            have hOut := plan_rooted_of_probe_local r light (hRootP d hd)
            obtain ⟨g, memG, sameG⟩ := hOut.here
            exact ⟨g, memG, sameG.name⟩
          exact ⟨liftRoot ResidentNumeric.validateNaturalFunction (by simp [numericReadDeps]),
            liftRoot ResidentNumeric.naturalLowFunction (by simp [numericReadDeps]),
            liftRoot ResidentNumeric.naturalHighFunction (by simp [numericReadDeps])⟩
        · exact .inr ⟨pre2, post, hSs,
            fun hm => hNoBA (List.mem_append_right _ hm),
            fun hm => hNoStr (List.mem_append_right _ hm)⟩

private theorem numericReadBeforeTarget_start {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (_ : compileBinaryArtifact program entries = .ok art)
    (_ : ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d))
    (_ : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    NumericReadBeforeTarget (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s := by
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
  refine ⟨?_, .inr ⟨(ResidentLinker.availableCommonSteps (prepare art.source)).toList, _, hSplitNum, ?_, ?_⟩⟩
  · intro st hMem
    rw [hSplitNum] at hMem
    rcases List.mem_append.mp hMem with hC | hF
    · unfold ResidentLinker.availableCommonSteps at hC
      have hIn := (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
      constructor <;> (intro hEq; subst hEq; simp [ResidentLinker.commonSteps] at hIn)
    · constructor <;> (intro hEq; subst hEq; simp at hF)
  · intro hIn
    unfold ResidentLinker.availableCommonSteps at hIn
    have hC := (Array.mem_filter.mp (Array.mem_toList_iff.mp hIn)).1
    simp [ResidentLinker.commonSteps] at hC
  · intro hIn
    unfold ResidentLinker.availableCommonSteps at hIn
    have hC := (Array.mem_filter.mp (Array.mem_toList_iff.mp hIn)).1
    simp [ResidentLinker.commonSteps] at hC

private theorem kept_of_linked_rooted {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {fs : List FwFunction}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (hInv : ∀ u ∈ fs, ReadHelperInvariants u)
    (hRoot : ∀ {p lMod s x : FwModule} {d : ResidentPanicReport.Descriptor},
      ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d) →
      Linker.Front { ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
          (entries.map Fir.Wasm.Symbol.binaryName) with
          publicExports := (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
            (entries.map Fir.Wasm.Symbol.binaryName)).publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      applyStepsPlanned s.functions.size
        (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
          (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList #[] s = .ok x →
      (x = lMod ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok lMod) →
      ∀ u ∈ fs, Rooted x.functions u) :
    Kept art.linked.functions fs := by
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
  have hRootX := hRoot hInst hFront hSteps hEnding
  obtain ⟨ρ, moves, _⟩ := FirTalos.Linker.last_places hEnding
  intro u hu there
  have hInvU := hInv u hu
  obtain ⟨g, memG, sameG⟩ := (hRootX u hu).here
  have back : ∃ h ∈ lMod.functions, h.name = u.name := by
    obtain ⟨g1, mem1, eq1⟩ := there
    obtain ⟨h1, memH1, eqH1⟩ := reserveRange_names hRes mem1
    rcases installBounds_names memH1 with bad | ⟨k1, memK1, eqK1⟩
    · exact absurd ((eq1.symm.trans eqH1.symm).trans bad) hInvU.free.2.1
    · exact ⟨k1, memK1, eqK1.trans (eqH1.trans eq1)⟩
  obtain ⟨h1, memH1, eqH1⟩ := back
  have atL := moves g memG ⟨h1, memH1, eqH1.trans sameG.name.symm⟩
  have atOut := reserveRange_keeps hRes
    (installBounds_keeps _ _ atL (by show Linker.Free g.name; rw [sameG.name]; exact hInvU.free))
    (by show g.name ≠ ResidentAllocator.rewindName; rw [sameG.name]; exact hInvU.free.1)
  exact ⟨_, atOut, sameG.name, sameG.params, sameG.results, sameG.locals,
    by dsimp only; rw [sameG.body, hInvU.still ρ]⟩

private theorem steps_numericReadDeps_rooted (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false) :
    ∀ {m out : FwModule}, applySteps false steps m = .ok out →
      ∀ pre post, steps = pre ++ .numericAvailable :: post →
      ∀ d ∈ numericReadDeps, Rooted out.functions d := by
  induction steps with
  | nil => intro m out ok pre _ hEq; cases pre <;> simp at hEq
  | cons s xs ih =>
    intro m out ok pre post hEq d hd
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have lightRest : ∀ t ∈ xs, isTailCallStep t = false := fun t ht => light t (List.mem_cons_of_mem s ht)
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hR := numericAvailable_installs_readDeps first d hd
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
      exact hR.next track.stay track.names
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact ih lightRest rest pre' post rfl d hd

private theorem planned_numericReadDeps_rooted (k : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) {m out : FwModule},
      (∀ s ∈ pending, isTailCallStep s = false) →
      applyStepsPlanned k steps pending m = .ok out →
      (∀ pre post, pending.toList ++ steps = pre ++ .numericAvailable :: post →
        ∀ d ∈ numericReadDeps, Rooted out.functions d) ∧
      ((∀ d ∈ numericReadDeps, Rooted m.functions d) →
        ∀ d ∈ numericReadDeps, Rooted out.functions d) := by
  have batchRoot : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      (∀ d ∈ numericReadDeps, Rooted a.functions d) → ∀ d ∈ numericReadDeps, Rooted b.functions d := by
    intro xs a b light ok hR d hd
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact hR d hd
    · exact plan_keeps_rooted r light (hR d hd)
  have batchInstall : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) →
      xs.toList = pre ++ .numericAvailable :: post →
      applyPersistentPlan xs a = .ok b →
      ∀ d ∈ numericReadDeps, Rooted b.functions d := by
    intro xs a b pre post light hEq ok d hd
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · exact plan_rooted_of_probe_local r light
        (steps_numericReadDeps_rooted xs.toList (fun s hs => light s (by simpa using hs)) r.steps pre post hEq d hd)
  induction steps with
  | nil =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    exact ⟨fun pre post hEq => batchInstall light (by simpa using hEq) ok, fun hR => batchRoot light ok hR⟩
  | cons s xs ih =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
      have hTailKeep : (∀ d ∈ numericReadDeps, Rooted a.functions d) →
          ∀ d ∈ numericReadDeps, Rooted (helperTailCalls k a).functions d := fun hR d hd =>
        (tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k a).roots d (hR d hd)
      refine ⟨?_, fun hR => ihK (hTailKeep (batchRoot light first hR))⟩
      intro pre post hEq
      rcases splitList hEq with ⟨pre1, post1, hPend, _⟩ | ⟨pre2, rfl, hTailEq⟩
      · exact ihK (hTailKeep (batchInstall light hPend first))
      · cases pre2 with
        | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; obtain ⟨rfl, _⟩ := hTailEq; simp [isTailCallStep] at hTail
        | cons s0 pre2' =>
          simp only [List.cons_append, List.cons.injEq] at hTailEq
          obtain ⟨rfl, hXs⟩ := hTailEq
          exact ihI pre2' post (by simpa using hXs)
    · split at ok
      · next plain mat =>
        have hCache : s = .cacheSets := by
          cases s <;> simp [isTailCallStep, requiresMaterializedBodies] at plain mat ⊢
        subst hCache
        obtain ⟨a, first, rest⟩ := bind_ok ok
        obtain ⟨b, second, run⟩ := bind_ok rest
        obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
        have hCacheKeep : (∀ d ∈ numericReadDeps, Rooted a.functions d) →
            ∀ d ∈ numericReadDeps, Rooted b.functions d := by
          intro hR d hd
          have hSteps : applySteps false [.cacheSets] a = .ok b := by rw [applySteps, second]; rfl
          have track := steps_track (W := fun _ => False) [.cacheSets]
            (fun t ht => ⟨by rw [List.mem_singleton.mp ht]; rfl, fun _ x => x.elim⟩) a b hSteps
          exact (hR d hd).next track.stay track.names
        refine ⟨?_, fun hR => ihK (hCacheKeep (batchRoot light first hR))⟩
        intro pre post hEq
        rcases splitList hEq with ⟨pre1, post1, hPend, _⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihK (hCacheKeep (batchInstall light hPend first))
        · cases pre2 with
          | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; cases hTailEq.1
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            exact ihI pre2' post (by simpa using hXs)
      · next plain _ =>
        have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
          simp [List.append_assoc]
        have lightPush : ∀ t ∈ pending.push s, isTailCallStep t = false := by
          intro t ht
          rcases Array.mem_push.mp ht with ht | rfl
          · exact light t ht
          · simpa using plain
        obtain ⟨ihI, ihK⟩ := ih (pending.push s) lightPush ok
        exact ⟨fun pre post hEq => ihI pre post (hPush.trans hEq), ihK⟩

/-! ## Section 3: Complete Unconditional `ByteArray.get` Entry (`tableHostIn`) -/

def ByteArrayGetOwn (n : Name) : Prop := n = ``ByteArray.get

/-- Signature-only typing predicate for `ByteArray.get` (zero conditions on call arguments). -/
def ByteArrayGetTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``ByteArray.get ∧
  ∃ d attr p0 p1 p2,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1, p2] ∧ p0.borrow = true ∧ p1.borrow = true ∧
    ImpureType.ofExpr? p2.type = some .erased ∧
    ImpureType.ofExpr? d.type = some (.scalar .uint8)

/-- Unconditional `tablePrimitives` / `scalarPrimitives` meaning for `ByteArray.get` on
every well-formed typed request (accepting both immediate and heap `Nat` indices and both
`.erased` and `.tagged` proof arguments via `Leaf Gone`). -/
theorem byteArrayGet_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : ByteArrayGetTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ (b : UInt8), ∀ w,
      tablePrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none ∧
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none := by
  obtain ⟨hName, d, attr, p0, p1, p2, found, ext, _, ps, hB0, hB1, hT2, hRet⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have hPriv : q.publicIO = false := by
    rw [← io]; exact prog.priv q.name d found attr ext
  have hMode : q.resultMode = .owned := by
    have hM := (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found
    rw [← mode, hM, hName]; rfl
  have hRes : q.result = .scalar .uint8 := Option.some.inj (result.symm.trans hRet)
  have hPs : q.params = #[p0, p1, p2] := params.trans ps
  obtain ⟨hSzEq, hEach⟩ := Spec.RC.bindParams_typed bound
  rw [hPs] at hSzEq hEach
  have hSz : q.args.size = 3 := by simpa using hSzEq.symm
  obtain ⟨v0, v1, v2, hArgs⟩ : ∃ v0 v1 v2, q.args = #[v0, v1, v2] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp [Array.size_eq_length_toList, hL] at hSz
      | cons b l2 =>
        cases l2 with
        | nil => simp [Array.size_eq_length_toList, hL] at hSz
        | cons c l3 =>
          cases l3 with
          | nil => exact ⟨a, b, c, Array.toList_inj.mp (by simpa using hL)⟩
          | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  rw [hArgs] at hEach
  obtain ⟨t2, w2, hTy2, hChk2⟩ := hEach (p2, v2) (by simp)
  cases Option.some.inj (hT2.symm.trans hTy2)
  have hV2 := checkedValue_erased hChk2
  unfold Spec.Request.typed at typed
  rw [hName, hPriv, hArgs] at typed
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes, Spec.provedIndex, beq_self_eq_true,
    Bool.or_true, Bool.true_or, Bool.not_true] at typed
  obtain ⟨⟨_, hAll⟩, hRange⟩ := typed
  have hAdm01 : Spec.ArgType.admits h v0 .bytes = true ∧ Spec.ArgType.admits h v1 .nat = true := by
    change ([Spec.ArgType.bytes, .nat, .any].zip [v0, v1, v2]).all
      (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact ⟨hAll.1, hAll.2.1⟩
  obtain ⟨l, c, ba, rfl, hCell, hObj⟩ :
      ∃ l c ba, v0 = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .byteArray ba := by
    cases v0 with
    | object ov =>
      cases ov with
      | heap l =>
        simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm01
        cases hC : h[l]? with
        | none => rw [hC] at hAdm01; cases hAdm01.1
        | some c =>
          rw [hC] at hAdm01; dsimp only at hAdm01
          cases hO : c.object with
          | byteArray ba => exact ⟨l, c, ba, rfl, hC, hO⟩
          | _ => rw [hO] at hAdm01; cases hAdm01.1
      | tagged _ _ => cases hAdm01.1
    | scalar _ | erased => cases hAdm01.1
  have hLiveL : Spec.LiveAt h l :=
    live l (.root (v := .object (.heap l)) (by rw [hArgs]; simp) rfl)
  obtain ⟨c', hCell', hCLive⟩ := hLiveL
  rw [hCell] at hCell'; cases hCell'
  obtain ⟨c1, idx, hCont1, hRead1⟩ := content_of_admits_nat hAdm01.2
    (fun l1 hp => live l1 (.root (by rw [hArgs]; simp) hp))
  have hIdxOf : Spec.indexOf h v1 = some idx := by
    cases v1 with
    | object ov =>
      cases ov with
      | tagged n hB =>
        simp only [content] at hCont1; cases hCont1
        simp only [Leaf.read] at hRead1; cases hRead1
        rfl
      | heap l1 =>
        simp only [content] at hCont1
        cases hC1 : h[l1]? with
        | none => simp [hC1] at hCont1
        | some cell1 =>
          simp only [hC1, Option.bind_eq_bind, Option.bind_some] at hCont1
          cases hIf1 : (cell1.live && isLeaf cell1.object) with
          | false => simp [hIf1] at hCont1
          | true =>
            simp only [hIf1, ↓reduceIte, Option.some.injEq] at hCont1
            subst hCont1
            cases hO1 : cell1.object <;> simp [hO1, Leaf.read] at hRead1
            subst hRead1
            cases cell1
            simp only at hO1 hC1
            subst hO1
            simp [Spec.indexOf, hC1]
    | scalar _ | erased => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm01
  cases c with
  | mk obj rc pers frz liveFlag =>
    simp only at hObj hCLive
    subst hObj; subst hCLive
    change Spec.inRange h [.object (.heap l), v1, v2] = true at hRange
    simp only [Spec.inRange, Spec.lengthOf, hCell, hIdxOf, decide_eq_true_eq] at hRange
    have hIf : (if h : idx < ba.size then some (ba.get idx h) else none) =
        some (ba.get idx hRange) := by
      split
      · rfl
      · contradiction
    have hCore : ∃ c2, allLent q.params q.args = true ∧
        contents h q.args = some [.leaf (.byteArray ba), c1, c2] ∧
        (leafTable q.name).bind (fun f => f [.leaf (.byteArray ba), c1, c2]) =
          some (.scalar (.uint8 (ba.get idx hRange))) := by
      rcases hV2 with hE | ⟨k, hB, hE⟩
      · subst hE
        refine ⟨.erased,
          by simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?],
          by unfold contents; rw [hArgs]; change [_, _, _].mapM (content h) = _; simp only [List.mapM_cons, List.mapM_nil, hCont1]; simp [content, hCell, isLeaf], ?_⟩
        rw [hName]
        change fn3? (fun (b : ByteArray) (i : Nat) (_ : Gone) =>
          if h : i < b.size then some (b.get i h) else none)
          [.leaf (.byteArray ba), c1, .erased] =
          some (.scalar (.uint8 (ba.get idx hRange)))
        unfold fn3?
        rw [show (Leaf.read (Content.leaf (.byteArray ba)) : Option ByteArray) = some ba from rfl,
          hRead1, show (Leaf.read Content.erased : Option Gone) = some {} from rfl]
        simp only [Bind.bind, Option.bind, pure]
        rw [hIf]; rfl
      · subst hE
        refine ⟨.tagged k hB,
          by simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?],
          by unfold contents; rw [hArgs]; change [_, _, _].mapM (content h) = _; simp only [List.mapM_cons, List.mapM_nil, hCont1]; simp [content, hCell, isLeaf], ?_⟩
        rw [hName]
        change fn3? (fun (b : ByteArray) (i : Nat) (_ : Gone) =>
          if h : i < b.size then some (b.get i h) else none)
          [.leaf (.byteArray ba), c1, .tagged k hB] =
          some (.scalar (.uint8 (ba.get idx hRange)))
        unfold fn3?
        rw [show (Leaf.read (Content.leaf (.byteArray ba)) : Option ByteArray) = some ba from rfl,
          hRead1, show (Leaf.read (Content.tagged k hB) : Option Gone) = some {} from rfl]
        simp only [Bind.bind, Option.bind, pure]
        rw [hIf]; rfl
    obtain ⟨c2, hLent, hCont, hTab⟩ := hCore
    refine ⟨ba.get idx hRange, fun w => ?_⟩
    have hS : scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (ba.get idx hRange))) h w none := by
      change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
      unfold leafMeaning
      simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
        Spec.ScalarValue.type]
      rfl
    have hNotArr : isArrayRead q.name = false := by rw [hName]; rfl
    exact ⟨by simp only [tablePrimitives, Contract.Primitives.select, hNotArr, Bool.false_eq_true,
      ↓reduceIte]; exact hS, hS⟩

/-- Complete unconditional `Served` proof over `tableHost` for `ByteArray.get`. -/
theorem byteArrayGetServed : Served tablePrimitives tableHost ByteArrayGetTyped where
  total w prog t wf typed live _ :=
    let ⟨_, eq⟩ := byteArrayGet_answers prog t wf typed live
    ⟨_, _, (eq w).1⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live mem vals ok := by
    obtain ⟨b, eq⟩ := byteArrayGet_answers prog t wf typed live
    rw [(eq w).1] at ok
    cases ok
    refine .inr ⟨lane (.uint8 b), s, am, ?_, Nat.le_refl _, .refl _, mem, lane_rel (.uint8 b),
      Nat.le_refl _, Nat.le_add_right _ _⟩
    have hIo : (m.metaOf q.name).publicIO = false := by
      obtain ⟨_, d, found, ext, _⟩ := wf
      exact prog.priv q.name d found _ ext
    have hNotArr : isArrayRead q.name = false := by rw [t.1]; rfl
    have hEq := scalar_target prog.priv wf live mem.heap vals (eq w).2
    simp only [scalarExternalTarget, withPublicHost, hIo, Bool.false_eq_true, ↓reduceIte] at hEq
    simp only [tableHost, hNotArr, Bool.false_eq_true, ↓reduceIte]
    exact hEq

/-- Complete `HelperInstalled` for `ByteArray.get` over `closedApplicationAvailablePolicy`. -/
def byteArrayGetInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ ByteArrayGetOwn n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ ByteArrayGetOwn n ∧
        p = [.call (.declaration byteArrayGetTrusted.name)] ∧ fs = [byteArrayGetTrusted]) :=
  .of_steps NumericReadBeforeTarget (fun _ _ _ => True) numericReadBeforeTarget_invariant (fun _ => .any)
    (fun ok install front => ⟨numericReadBeforeTarget_start ok install front, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hOwn⟩ s nc light ss m out ready run
      rw [ByteArrayGetOwn] at hOwn; subst hOwn
      have hNoBA1 : s ≠ .byteArraysAvailable := (ready.1 s (by simp)).1
      have hNoStr1 : s ≠ .stringOperations := (ready.1 s (by simp)).2
      have hOut : OutsideOtherFamilies ``ByteArray.get :=
        outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
      have mkSame : Slots ``ByteArray.get ``ByteArray.get m.functions out.functions →
          StepAt (fun p fs => ∃ k, CallTarget.declaration ``ByteArray.get = CallTarget.declaration k ∧
            ByteArrayGetOwn k ∧ p = [.call (.declaration byteArrayGetTrusted.name)] ∧
            fs = [byteArrayGetTrusted]) (.declaration ``ByteArray.get) m out := fun rows => by
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      by_cases hBA2 : s = .byteArraysTrustedAvailable
      · subst hBA2
        rcases byteArrayGet_step_installs run with hId | ⟨hHas, hSl⟩
        · exact mkSame hId
        · have hNumM : HasNumericReadNames m := by
            rcases ready.2 with hIn | ⟨pre, post, hEq, hNoBA, _⟩
            · exact hIn
            · cases pre with
              | nil => simp at hEq
              | cons p0 pre' =>
                simp only [List.cons_append, List.cons.injEq] at hEq
                exact absurd (hEq.1 ▸ List.mem_cons_self) hNoBA
          have hDecMem : ∃ g ∈ out.functions, g.name = ResidentByteArray.decodeNatural32Name := by
            obtain ⟨g, hG, hSame⟩ := hHas ResidentByteArray.decodeNatural32Function (by simp)
            exact ⟨g, hG, hSame.name⟩
          have hRoot : Rooted out.functions byteArrayGetTrusted := by
            refine ⟨hHas byteArrayGetTrusted (by simp), byteArrayGetTrusted_invariants.settled,
              ?_, byteArrayGetTrusted_invariants.helper, byteArrayGetTrusted_invariants.real⟩
            refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
            have hL : declCalls byteArrayGetTrusted.body = [ResidentByteArray.decodeNatural32Name] := rfl
            rw [hL, List.mem_singleton] at h; subst h; exact hDecMem
          rw [← byteArrayGetTrusted_name] at hSl
          refine ⟨_, .inr ⟨[byteArrayGetTrusted], ⟨``ByteArray.get, rfl, rfl, rfl, rfl⟩,
            by simpa using hRoot, by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          exact ⟨g, there, (slot cells).2⟩
      · by_cases hStr2 : s = .stringOperationsAvailable
        · subst hStr2
          apply mkSame
          have hNotStr : ``ByteArray.get ∉ ResidentString.availableExternalDeclarations.toList := by
            intro hm
            have hCheck : !ResidentString.availableExternalDeclarations.contains ``ByteArray.get = true := by
              decide +kernel
            have hYes := Array.contains_iff_exists_mem_beq.mpr
              ⟨``ByteArray.get, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
            rw [hYes] at hCheck; cases hCheck
          unfold applyStep at run; dsimp only at run
          have ok' := transform_ok run
          unfold ResidentString.internalizeAvailable at ok'
          dsimp only at ok'
          split at ok'
          · cases ok'; exact .refl _ _
          · have hSl := string_selected_slots hOut.2.2.2.2.2.2.1 m _ out ok'
            rwa [not_contains_filter hNotStr] at hSl
        · exact mkSame (other_step_slots_id hOut nc light hNoStr1 hStr2 hNoBA1 hBA2 run))
    (by rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl⟩ _ there; exact there _ rfl)

/-- The 6 family steps in `closedApplicationFamilySteps` strictly before `.byteArraysTrustedAvailable`. -/
def PreByteArrayFamilyStep (s : ResidentLinker.Step) : Prop :=
  s = .numericAvailable ∨ s = .bigNumeric ∨ s = .natArithmeticAvailable ∨
  s = .fixedWidthAvailable ∨ s = .floatAvailable ∨ s = .arraysTrustedAvailable

def PreByteArrayStep (s : ResidentLinker.Step) : Prop :=
  s ∈ ResidentLinker.commonSteps.toList ∨ PreByteArrayFamilyStep s

private theorem preByteArrayStep_keeps_import {s : ResidentLinker.Step} (hPre : PreByteArrayStep s)
    {m out : FwModule} (h : HasExtImport ``ByteArray.get m) (ok : applyStep false s m = .ok out) :
    HasExtImport ``ByteArray.get out := by
  have hNeTag : ``ByteArray.get ≠ ResidentRuntime.getObjTagNatDeclaration := by decide
  have hNeU32 : ``ByteArray.get ≠ `UInt32.decEq := by decide
  rcases hPre with hCommon | hFam
  · simp only [ResidentLinker.commonSteps, List.mem_cons, List.not_mem_nil, or_false] at hCommon
    rcases hCommon with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold applyStep at ok; dsimp only at ok; exact runtimeOpWithRewrites_keeps_import h (transform_ok ok)
    · unfold applyStep at ok; dsimp only at ok; exact runtimeOp_keeps_import h (transform_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentRuntime.internalizeGetObjTagNat m false) := by
        unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]
        post
        · exact h
        · exact hasExtImport_of_decl_filter h fun imp hKey => by
            simp [Fir.Wasm.Import.declaration?, hKey, hNeTag]
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentRuntime.internalizeReadProjections m false) := by
        unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]
        repeat' with_reducible first
          | refine Post.pure ?_ | refine Post.pureBind ?_
          | refine Post.runtimeOpsUnchecked_of h rfl fun _ h1 => ?_
          | refine Post.keep fun _ _ => ?_
        exact h1
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentAllocator.install m false) := by
        unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post; all_goals exact h
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hG : ∀ (b : Bool) (g), (if b then installClosureApplicationGlobals m else (m, g)).1.imports = m.imports :=
        fun b _ => by cases b <;> rfl
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentRuntime.internalizeClosureProjections m false) := by
        unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]
        repeat' with_reducible first
          | refine Post.pure ?_ | refine Post.pureBind ?_
          | refine Post.runtimeOpsUnchecked_of h (hG _ _) fun _ h1 => ?_
          | refine Post.keep fun _ _ => ?_
        exact h1
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentRuntime.internalizeClosureMatches m false) := by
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
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentConstructor.internalizeConstructors m false) := by
        unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]; post
        exact hasExtImport_of_runtime_filter h _
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentLiteral.internalizeImmediateNaturals m false) := by
        unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
        simp only [Bool.false_eq_true, ite_false]; post
        exact hasExtImport_of_runtime_filter h _
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentClosureAllocation.internalizePartialApplications m false) := by
        unfold ResidentClosureAllocation.internalizePartialApplications; simp only [Bool.false_eq_true, ite_false]; post
        exact hasExtImport_of_runtime_filter h _
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentMutation.internalizeSetters m false) := by
        unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
        repeat' with_reducible first
          | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
          | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
          | refine Post.keep fun _ _ => ?_
        exact h1
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentReferenceCount.internalizeIncrements m false) := by
        unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]; post
        exact hasExtImport_of_runtime_filter h _
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hSpec : HasExtImport ``ByteArray.get (ResidentRelease.specializeCheckedDecrements m) :=
        hasExtImport_of_runtime_filter h _
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentRelease.internalizeReleases m false) := by
        unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]; post
        exact hasExtImport_of_runtime_filter hSpec _
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentMutation.internalizeTagSetters m false) := by
        unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
        repeat' with_reducible first
          | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
          | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
          | refine Post.keep fun _ _ => ?_
        exact h1
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentCache.internalizeCacheSets m false) := by
        unfold ResidentCache.internalizeCacheSets; simp only [Bool.false_eq_true, ite_false]
        repeat' with_reducible first
          | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
          | exact Post.throwBind | refine Post.pureBind ?_
          | refine Post.cacheRewind_of h rfl fun _ h1 => ?_
          | refine Post.keep fun _ _ => ?_ | split
        all_goals first | exact h | exact h1 | exact hasExtImport_of_runtime_filter h _
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      exact scalarBox_keeps_import hNeU32 h (transform_ok ok)
  · rcases hFam with rfl | rfl | rfl | rfl | rfl | rfl
    · have hNot : ResidentNumeric.externalDeclarations.contains ``ByteArray.get = false := by decide +kernel
      unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentNumeric.internalizeAvailable m false) := by
        unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
        exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
      exact hP out ok'
    · unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentBigNumeric.internalize m false) := by
        unfold ResidentBigNumeric.internalize; simp only [Bool.false_eq_true, ite_false]; post
        obtain ⟨imp, hMem, hKey⟩ := h; exact ⟨imp, hMem, hKey⟩
      exact hP out ok'
    · have hNot : ResidentNatArithmetic.externalDeclarations.contains ``ByteArray.get = false := by decide +kernel
      unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentNatArithmetic.internalizeAvailable m false) := by
        unfold ResidentNatArithmetic.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
        all_goals first
          | (obtain ⟨imp, hMem, hKey⟩ := h; exact ⟨imp, hMem, hKey⟩)
          | exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
      exact hP out ok'
    · have hNot : ResidentFixedWidth.externalDeclarations.contains ``ByteArray.get = false := by decide +kernel
      unfold applyStep at ok; dsimp only at ok
      exact fixedWidthAvailable_keeps_import hNot h (transform_ok ok)
    · have hNot : ResidentFloat.externalDeclarations.contains ``ByteArray.get = false := by decide +kernel
      unfold applyStep at ok; dsimp only at ok
      have ok' := transform_ok ok
      have hP : Post (HasExtImport ``ByteArray.get) (ResidentFloat.internalizeAvailable m false) := by
        unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
        repeat' with_reducible first
          | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
          | exact Post.throwBind | refine Post.floatRt h fun _ h1 => ?_
          | refine Post.keep fun _ _ => ?_
        all_goals first | exact h | exact hasExtImport_of_contains_filter h1 (not_contains_of_filter_subset hNot)
      exact hP out ok'
    · have hNot : ResidentArray.availableExternalDeclarations.contains ``ByteArray.get = false := by decide +kernel
      unfold applyStep at ok; dsimp only at ok
      exact arraysTrustedAvailable_keeps_import hNot h (transform_ok ok)

private theorem applyPersistentPlan_keeps_byteArrayGet
    {xs : Array ResidentLinker.Step} {m out : FwModule}
    (hPre : ∀ s ∈ xs, PreByteArrayStep s)
    (h : HasExtImport ``ByteArray.get m)
    (ok : applyPersistentPlan xs m = .ok out) :
    HasExtImport ``ByteArray.get out := by
  have hLoop : ∀ (ss : List ResidentLinker.Step) {a b : FwModule},
      (∀ s ∈ ss, PreByteArrayStep s) → HasExtImport ``ByteArray.get a →
      applySteps false ss a = .ok b → HasExtImport ``ByteArray.get b := by
    intro ss
    induction ss with
    | nil => intro a b _ hA okS; rw [applySteps] at okS; cases okS; exact hA
    | cons s tl ih =>
      intro a b hP hA okS
      rw [applySteps] at okS
      obtain ⟨mid, h1, h2⟩ := bind_ok okS
      exact ih (fun t ht => hP t (List.mem_cons_of_mem s ht))
        (preByteArrayStep_keeps_import (hP s (by simp)) hA h1) h2
  unfold applyPersistentPlan at ok
  split at ok
  · cases ok; exact h
  · split at ok
    · simp [throw, Except.bind, bind] at ok
    · dsimp only at ok
      obtain ⟨planned, okSteps, ok⟩ := bind_ok ok
      have hPlanned := hLoop xs.toList (fun s hs => hPre s (by simpa using hs)) (a := probeModule m) h okSteps
      refine (show Post (HasExtImport ``ByteArray.get) _ from ?_) out ok
      post
      exact hasExtImport_of_runtime_filter hPlanned _

open private internalizeSelected trustedCalls selectedInternalHelperNames functionsFor
  from Fir.Wasm.Emit.ResidentByteArray in
private theorem byteArrayTrusted_installs_decodeNat32 {m out : FwModule}
    (hImp : HasExtImport ``ByteArray.get m)
    (hNum : HasNumericReadNames m)
    (ok : applyStep false .byteArraysTrustedAvailable m = .ok out) :
    Rooted out.functions ResidentByteArray.decodeNatural32Function := by
  have hNumOut : HasNumericReadNames out :=
    ⟨applyStep_keeps_name rfl hNum.1 ok, applyStep_keeps_name rfl hNum.2.1 ok,
     applyStep_keeps_name rfl hNum.2.2 ok⟩
  obtain ⟨imp, hMem, hKey⟩ := hImp
  obtain ⟨idxImp, hLtImp, hAtImp⟩ := Array.mem_iff_getElem.mp hMem
  have hAny : m.imports.any (·.declaration? == some ``ByteArray.get) = true :=
    Array.any_eq_true.mpr ⟨idxImp, hLtImp, by rw [hAtImp]; simp [Fir.Wasm.Import.declaration?, hKey]⟩
  have hInDecl : ``ByteArray.get ∈ ResidentByteArray.externalDeclarations := by decide +kernel
  set ds := ResidentByteArray.externalDeclarations.filter
    (fun d => m.imports.any (·.declaration? == some d))
  have hInDs : ``ByteArray.get ∈ ds := Array.mem_filter.mpr ⟨hInDecl, hAny⟩
  have hDsNonEmpty : ds.isEmpty = false := by
    cases hE : ds.isEmpty with
    | false => rfl
    | true =>
      have hNil : ds = #[] := Array.isEmpty_iff.mp hE
      rw [hNil] at hInDs; exact absurd hInDs (by simp)
  have hDsC : ds.contains ``ByteArray.get = true :=
    Array.contains_iff_exists_mem_beq.mpr ⟨``ByteArray.get, hInDs, beq_self_eq_true _⟩
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  unfold ResidentByteArray.internalizeAvailableTrusted at ok'
  dsimp only at ok'
  change (if ds.isEmpty = true then Except.ok m else _) = .ok out at ok'
  rw [hDsNonEmpty] at ok'
  simp only [Bool.false_eq_true, ↓reduceIte] at ok'
  have hSel : ∃ mid, internalizeSelected mid ds trustedCalls false = .ok out := by
    split at ok'
    · obtain ⟨mid, hP, hS⟩ := bind_ok ok'; cases hP; exact ⟨m, hS⟩
    · obtain ⟨mid, _, hS⟩ := bind_ok ok'; exact ⟨mid, hS⟩
  obtain ⟨mid, hSelOk⟩ := hSel
  have hDecInInt : ResidentByteArray.decodeNatural32Name ∈ selectedInternalHelperNames ds trustedCalls := by
    have hOr : (ds.contains `ByteArray.copySlice || ds.contains `ByteArray.get) = true := by
      rw [hDsC, Bool.or_true]
    have hPush2 : ∀ (a : Array Name) (c : Bool) (x y : Name),
        ResidentByteArray.decodeNatural32Name ∈ a →
        ResidentByteArray.decodeNatural32Name ∈ (if c then (a.push x).push y else a) := by
      intro a c x y ha; cases c; exact ha; exact Array.mem_push_of_mem _ (Array.mem_push_of_mem _ ha)
    unfold selectedInternalHelperNames
    dsimp only
    simp only [hOr, ↓reduceIte]
    exact hPush2 _ _ _ _ (Array.mem_push_self ..)
  have hSelDec : (selectedInternalHelperNames ds trustedCalls ++
      ds.map ResidentByteArray.externalName).contains
      ResidentByteArray.decodeNatural32Function.name = true :=
    Array.contains_iff_exists_mem_beq.mpr ⟨_, Array.mem_append_left _ hDecInInt, beq_self_eq_true _⟩
  have hDecOut : ResidentByteArray.decodeNatural32Function ∈ out.functions := by
    have hP : Post (fun o => ResidentByteArray.decodeNatural32Function ∈ o.functions)
        (internalizeSelected mid ds trustedCalls false) := by
      unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]; post
      all_goals exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨by simp [functionsFor, trustedCalls], hSelDec⟩)
    exact hP out hSelOk
  refine ⟨⟨_, hDecOut, .refl _⟩, byteArrayDecodeNat32_invariants.settled, ?_,
    byteArrayDecodeNat32_invariants.helper, byteArrayDecodeNat32_invariants.real⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
  have hL : declCalls ResidentByteArray.decodeNatural32Function.body =
      [ResidentNumeric.validateNaturalName, ResidentNumeric.naturalHighName,
       ResidentNumeric.naturalLowName] := rfl
  rw [hL] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact hNumOut.1
  · exact hNumOut.2.2
  · exact hNumOut.2.1

private theorem steps_byteArrayDecode_rooted (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false) :
    ∀ {m out : FwModule}, applySteps false steps m = .ok out →
      ∀ pre post, steps = pre ++ .byteArraysTrustedAvailable :: post →
      (∀ s ∈ pre, PreByteArrayStep s) → HasExtImport ``ByteArray.get m →
      (HasNumericReadNames m ∨ .numericAvailable ∈ pre) →
      Rooted out.functions ResidentByteArray.decodeNatural32Function := by
  induction steps with
  | nil => intro m out ok pre _ hEq _ _ _; cases pre <;> simp at hEq
  | cons s xs ih =>
    intro m out ok pre post hEq hPre hImp hNum
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have lightRest : ∀ t ∈ xs, isTailCallStep t = false := fun t ht => light t (List.mem_cons_of_mem s ht)
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hNumM : HasNumericReadNames m := by rcases hNum with hIn | hBad; exact hIn; cases hBad
      have hRootA := byteArrayTrusted_installs_decodeNat32 hImp hNumM first
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
      exact hRootA.next track.stay track.names
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hA := preByteArrayStep_keeps_import (hPre s (by simp)) hImp first
      have hNumA : HasNumericReadNames a ∨ .numericAvailable ∈ pre' := by
        rcases hNum with hIn | hMem
        · exact .inl ⟨applyStep_keeps_name (light s (by simp)) hIn.1 first,
            applyStep_keeps_name (light s (by simp)) hIn.2.1 first,
            applyStep_keeps_name (light s (by simp)) hIn.2.2 first⟩
        · rcases List.mem_cons.mp hMem with rfl | hTl
          · left
            have hR := numericAvailable_installs_readDeps first
            have h1 := (hR ResidentNumeric.validateNaturalFunction (by simp [numericReadDeps])).here
            have h2 := (hR ResidentNumeric.naturalLowFunction (by simp [numericReadDeps])).here
            have h3 := (hR ResidentNumeric.naturalHighFunction (by simp [numericReadDeps])).here
            exact ⟨⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2.name⟩,
              ⟨h2.choose, h2.choose_spec.1, h2.choose_spec.2.name⟩,
              ⟨h3.choose, h3.choose_spec.1, h3.choose_spec.2.name⟩⟩
          · exact .inr hTl
      exact ih lightRest rest pre' post rfl (fun t ht => hPre t (List.mem_cons_of_mem s ht)) hA hNumA

private theorem planned_byteArrayDecode_rooted (k : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) {m out : FwModule},
      (∀ s ∈ pending, isTailCallStep s = false) →
      applyStepsPlanned k steps pending m = .ok out →
      (∀ pre post, pending.toList ++ steps = pre ++ .byteArraysTrustedAvailable :: post →
        (∀ s ∈ pre, PreByteArrayStep s) → HasExtImport ``ByteArray.get m →
        (HasNumericReadNames m ∨ .numericAvailable ∈ pre) →
        Rooted out.functions ResidentByteArray.decodeNatural32Function) ∧
      (Rooted m.functions ResidentByteArray.decodeNatural32Function →
        Rooted out.functions ResidentByteArray.decodeNatural32Function) := by
  have batchRoot : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      Rooted a.functions ResidentByteArray.decodeNatural32Function →
      Rooted b.functions ResidentByteArray.decodeNatural32Function := by
    intro xs a b light ok hR
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact hR
    · exact plan_keeps_rooted r light hR
  have batchInstall : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) →
      xs.toList = pre ++ .byteArraysTrustedAvailable :: post →
      (∀ s ∈ pre, PreByteArrayStep s) →
      applyPersistentPlan xs a = .ok b → HasExtImport ``ByteArray.get a →
      (HasNumericReadNames a ∨ .numericAvailable ∈ pre) →
      Rooted b.functions ResidentByteArray.decodeNatural32Function := by
    intro xs a b pre post light hEq hPre ok hImp hNum
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · have hNumP : HasNumericReadNames (probeModule a) ∨ .numericAvailable ∈ pre := by
        rcases hNum with ⟨hV, hL, hH⟩ | hm
        · left
          refine ⟨?_, ?_, ?_⟩
          · obtain ⟨g, mg, eg⟩ := hV; exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem mg), eg⟩
          · obtain ⟨g, mg, eg⟩ := hL; exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem mg), eg⟩
          · obtain ⟨g, mg, eg⟩ := hH; exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem mg), eg⟩
        · exact .inr hm
      exact plan_rooted_of_probe_local r light
        (steps_byteArrayDecode_rooted xs.toList (fun s hs => light s (by simpa using hs))
          r.steps pre post hEq hPre hImp hNumP)
  have batchKeepsNum : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      HasNumericReadNames a → HasNumericReadNames b := by
    intro xs a b light ok ⟨hV, hL, hH⟩
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨hV, hL, hH⟩
    · have lift1 : ∀ {d : FwFunction}, isHelper d.name = true → (∃ g ∈ a.functions, g.name = d.name) →
          ∃ g ∈ b.functions, g.name = d.name := by
        intro d hHelp ⟨g, mg, eg⟩
        have track := steps_track (W := fun _ => False) xs.toList
          (fun t mem => ⟨light t (by simpa using mem), fun _ x => x.elim⟩) (probeModule a) p r.steps
        obtain ⟨g', mg', eq'⟩ := track.names _ (Array.mem_push_of_mem _ (Array.mem_map_of_mem mg))
        exact plan_probed_helper_local r light hHelp ⟨g', mg', eq'.trans eg⟩
      exact ⟨lift1 numericValidate_invariants.helper hV,
        lift1 numericLow_invariants.helper hL,
        lift1 numericHigh_invariants.helper hH⟩
  have batchInstallNum : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) → xs.toList = pre ++ .numericAvailable :: post →
      applyPersistentPlan xs a = .ok b → HasNumericReadNames b := by
    intro xs a b pre post light hEq ok
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · have hR := steps_numericReadDeps_rooted xs.toList (fun s hs => light s (by simpa using hs)) r.steps pre post hEq
      have get1 : ∀ d ∈ numericReadDeps, ∃ g ∈ b.functions, g.name = d.name := fun d hd => by
        obtain ⟨g, mg, sg⟩ := (plan_rooted_of_probe_local r light (hR d hd)).here
        exact ⟨g, mg, sg.name⟩
      exact ⟨get1 ResidentNumeric.validateNaturalFunction (by simp [numericReadDeps]),
        get1 ResidentNumeric.naturalLowFunction (by simp [numericReadDeps]),
        get1 ResidentNumeric.naturalHighFunction (by simp [numericReadDeps])⟩
  induction steps with
  | nil =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    exact ⟨fun pre post hEq hPre hImp hNum => batchInstall light (by simpa using hEq) hPre ok hImp hNum,
      fun hR => batchRoot light ok hR⟩
  | cons s xs ih =>
    intro pending m out light ok
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
      have hTailKeep : Rooted a.functions ResidentByteArray.decodeNatural32Function →
          Rooted (helperTailCalls k a).functions ResidentByteArray.decodeNatural32Function := fun hR =>
        (tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k a).roots _ hR
      refine ⟨?_, fun hR => ihK (hTailKeep (batchRoot light first hR))⟩
      intro pre post hEq hPre hImp hNum
      rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
      · exact ihK (hTailKeep (batchInstall light hPend hPre first hImp hNum))
      · cases pre2 with
        | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; obtain ⟨rfl, _⟩ := hTailEq; simp [isTailCallStep] at hTail
        | cons s0 pre2' =>
          simp only [List.cons_append, List.cons.injEq] at hTailEq
          obtain ⟨rfl, hXs⟩ := hTailEq
          have hPrePend : ∀ t ∈ pending, PreByteArrayStep t := fun t ht =>
            hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
          have hImpA := applyPersistentPlan_keeps_byteArrayGet hPrePend hImp first
          have hLiftTail : HasNumericReadNames a → HasNumericReadNames (helperTailCalls k a) := by
            have one : ∀ {nm : Name}, (∃ g ∈ a.functions, g.name = nm) →
                ∃ g ∈ (helperTailCalls k a).functions, g.name = nm := by
              rintro nm ⟨g, mg, eg⟩
              obtain ⟨idx, hLt, rfl⟩ := Array.mem_iff_getElem.mp mg
              refine ⟨(helperTailCalls k a).functions[idx]'(by simp [helperTailCalls, hLt]),
                Array.getElem_mem (by simp [helperTailCalls, hLt]), ?_⟩
              simp only [helperTailCalls, Array.getElem_mapIdx]
              split
              · exact eg
              · unfold TailCall.rewriteFunction; split <;> exact eg
            intro hA; exact ⟨one hA.1, one hA.2.1, one hA.2.2⟩
          have hNumTail : HasNumericReadNames (helperTailCalls k a) ∨ .numericAvailable ∈ pre2' := by
            rcases hNum with hIn | hMemPre
            · exact .inl (hLiftTail (batchKeepsNum light first hIn))
            · rcases List.mem_append.mp hMemPre with hInPend | hInRest
              · obtain ⟨p1, p2, hPendSplit⟩ := List.append_of_mem hInPend
                exact .inl (hLiftTail (batchInstallNum light hPendSplit first))
              · rcases List.mem_cons.mp hInRest with hEqS | hInPre2'
                · rw [← hEqS] at hTail; simp [isTailCallStep] at hTail
                · exact .inr hInPre2'
          exact ihI pre2' post (by simpa using hXs)
            (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem s ht))) hImpA hNumTail
    · split at ok
      · next plain mat =>
        have hCache : s = .cacheSets := by
          cases s <;> simp [isTailCallStep, requiresMaterializedBodies] at plain mat ⊢
        subst hCache
        obtain ⟨a, first, rest⟩ := bind_ok ok
        obtain ⟨b, second, run⟩ := bind_ok rest
        obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
        have hCacheKeep : Rooted a.functions ResidentByteArray.decodeNatural32Function →
            Rooted b.functions ResidentByteArray.decodeNatural32Function := by
          intro hR
          have hSteps : applySteps false [.cacheSets] a = .ok b := by rw [applySteps, second]; rfl
          have track := steps_track (W := fun _ => False) [.cacheSets]
            (fun t ht => ⟨by rw [List.mem_singleton.mp ht]; rfl, fun _ x => x.elim⟩) a b hSteps
          exact hR.next track.stay track.names
        refine ⟨?_, fun hR => ihK (hCacheKeep (batchRoot light first hR))⟩
        intro pre post hEq hPre hImp hNum
        rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihK (hCacheKeep (batchInstall light hPend hPre first hImp hNum))
        · cases pre2 with
          | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; cases hTailEq.1
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            have hPrePend : ∀ t ∈ pending, PreByteArrayStep t := fun t ht =>
              hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
            have hImpA := applyPersistentPlan_keeps_byteArrayGet hPrePend hImp first
            have hImpB := preByteArrayStep_keeps_import
              (hPre .cacheSets (List.mem_append_right _ (by simp))) hImpA second
            have hLiftCache : HasNumericReadNames a → HasNumericReadNames b := fun hA =>
              ⟨applyStep_keeps_name rfl hA.1 second, applyStep_keeps_name rfl hA.2.1 second,
               applyStep_keeps_name rfl hA.2.2 second⟩
            have hNumB : HasNumericReadNames b ∨ .numericAvailable ∈ pre2' := by
              rcases hNum with hIn | hMemPre
              · exact .inl (hLiftCache (batchKeepsNum light first hIn))
              · rcases List.mem_append.mp hMemPre with hInPend | hInRest
                · obtain ⟨p1, p2, hPendSplit⟩ := List.append_of_mem hInPend
                  exact .inl (hLiftCache (batchInstallNum light hPendSplit first))
                · rcases List.mem_cons.mp hInRest with hEqS | hInPre2'
                  · cases hEqS
                  · exact .inr hInPre2'
            exact ihI pre2' post (by simpa using hXs)
              (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem .cacheSets ht))) hImpB hNumB
      · next plain _ =>
        have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
          simp [List.append_assoc]
        have lightPush : ∀ t ∈ pending.push s, isTailCallStep t = false := by
          intro t ht
          rcases Array.mem_push.mp ht with ht | rfl
          · exact light t ht
          · simpa using plain
        obtain ⟨ihI, ihK⟩ := ih (pending.push s) lightPush ok
        exact ⟨fun pre post hEq hPre hImp hNum => ihI pre post (hPush.trans hEq) hPre hImp hNum, ihK⟩

/-- **Compiled dependency shipping for `ByteArray.get`:** every helper in `byteArrayGetDeps`
is shipped intact (`Kept`) in `art.linked.functions`. -/
theorem compiled_byteArrayGet_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external ``ByteArray.get) :
    Kept art.linked.functions byteArrayGetDeps := by
  have hImpPrep : HasExtImport ``ByteArray.get (prepare art.source) := by
    have hIdx := compiled_prepared_external_import_index compiled srcAt key
    unfold FirTalos.findImportTarget? at hIdx
    obtain ⟨hLt, hAt, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hIdx
    have hDeclEq : (prepare art.source).imports[l].declaration? = some ``ByteArray.get := eq_of_beq hAt
    have hKeyEq : (prepare art.source).imports[l].key = .external ``ByteArray.get := by
      cases hK : (prepare art.source).imports[l].key <;>
        simp [Fir.Wasm.Import.declaration?, hK] at hDeclEq
      rw [hDeclEq]
    exact ⟨(prepare art.source).imports[l], Array.getElem_mem hLt, hKeyEq⟩
  refine kept_of_linked_rooted compiled ?_ ?_
  · intro u hu
    simp only [byteArrayGetDeps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact byteArrayDecodeNat32_invariants
    · exact numericValidate_invariants
    · exact numericHigh_invariants
    · exact numericLow_invariants
  · intro p lMod s x d hInst hFront hSteps _ u hu
    have hImpS : HasExtImport ``ByteArray.get s :=
      front_keeps_import (installFunctions_keeps_import (by decide) hImpPrep hInst) hFront
    have hSplitBA : (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
        (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
        ((ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
          [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
           .floatAvailable, .arraysTrustedAvailable]) ++
        .byteArraysTrustedAvailable ::
        [.natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
         .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals,
         .fallbacksAvailable, .directSelfTailCallsAvailable] := by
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
         .floatAvailable, .arraysTrustedAvailable], PreByteArrayStep st := by
      intro st hst
      rcases List.mem_append.mp hst with hC | hF
      · left
        unfold ResidentLinker.availableCommonSteps at hC
        exact Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
        rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [PreByteArrayFamilyStep]
    have hRootNum := (planned_numericReadDeps_rooted s.functions.size _ #[] (by simp) hSteps).1
      _ _ (by simpa using hSplitNum)
    have hRootDec := (planned_byteArrayDecode_rooted s.functions.size _ #[] (by simp) hSteps).1
      _ _ (by simpa using hSplitBA) hPreAll hImpS (.inr (by simp))
    simp only [byteArrayGetDeps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hRootDec
    · exact hRootNum ResidentNumeric.validateNaturalFunction (by simp [numericReadDeps])
    · exact hRootNum ResidentNumeric.naturalHighFunction (by simp [numericReadDeps])
    · exact hRootNum ResidentNumeric.naturalLowFunction (by simp [numericReadDeps])

/-- Complete `Operates` for `ByteArray.get` against `tableHost`. -/
theorem byteArrayGetOperates :
    Operates tableHost (fun m t => ∃ n, t = .declaration n ∧ ByteArrayGetTyped m n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ ByteArrayGetOwn n ∧
        p = [.call (.declaration byteArrayGetTrusted.name)] ∧ fs = [byteArrayGetTrusted])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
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
  rw [ByteArrayGetOwn] at hOwn; subst hOwn
  obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
  have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
  refine mode.lift at_ hostAt ?_
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved byteArrayGetTrusted (by simp) ⟨k, mem, eq'⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move byteArrayGetTrusted_invariants.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨_, decl, attr, _, _, _, found, ext, notPanic, _, _, _, _, hRet⟩ := typed
  have hOrd := ordinaryExternalImport_of_uint8 (l := l) site.program site.compiled site.imports
    found ext notPanic hRet
  have hIo : (mod.metaOf ``ByteArray.get).publicIO = false :=
    site.program.priv ``ByteArray.get decl found attr ext
  have hKept : Kept art.linked.functions byteArrayGetDeps :=
    compiled_byteArrayGet_kept_deps site.compiled srcAt key
  have op : ScalarHelperOperation (seen art hosted) hosted (typedTarget mod tables (tableHost mod))
      ``ByteArray.get l byteArrayGetTrusted :=
    retarget (scalarTarget_agrees_canonicalNatLive (n := ``ByteArray.get) rfl hIo)
      (byteArrayGet_trusted_operation (mod := mod) (art := seen art hosted) (hosted := hosted) (l := l)
        hKept hOrd)
  exact op site.bytes rfl site.resolved row orig at_ key same adapt func site.frontier store.scalar

/-- Complete `HelperEntry tablePrimitives tableHost` for `ByteArray.get`. -/
noncomputable def byteArrayGetEntryHost : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ ByteArrayGetTyped m n
  owns t := ∃ n, t = .declaration n ∧ ByteArrayGetOwn n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.1⟩
  make _ t p fs := ∃ n, t = .declaration n ∧ ByteArrayGetOwn n ∧
    p = [.call (.declaration byteArrayGetTrusted.name)] ∧ fs = [byteArrayGetTrusted]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro _ _ ⟨_, eq, h, _⟩ ⟨s, hs⟩; cases eq; rw [h] at hs; cases hs
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, _, _, found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact byteArrayGetTrusted_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro _ _ _ _ _ _ _ w prog ⟨_, eq, t⟩; cases eq; exact byteArrayGetServed.total w prog t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ prog ⟨_, eq, t⟩; cases eq; exact byteArrayGetServed.related prog t }
  installed := byteArrayGetInstalled
  operates := byteArrayGetOperates

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn`** for `ByteArray.get`. -/
noncomputable def byteArrayGetEntry : HelperEntry tablePrimitives tableHostIn :=
  byteArrayGetEntryHost.released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) fun w p ⟨_, eq, t⟩ wf typed live => by
    cases eq
    obtain ⟨b, hEq⟩ := byteArrayGet_answers p t wf typed live
    exact .inr ⟨_, (hEq w).1⟩

/-! ## Section 4: Complete Unconditional `String.getUTF8Byte` Entry (`tableHostIn`) -/

def StringGetUTF8ByteOwn (n : Name) : Prop := n = ``String.getUTF8Byte

/-- Signature-only typing predicate for `String.getUTF8Byte` (zero conditions on call arguments). -/
def StringGetUTF8ByteTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``String.getUTF8Byte ∧
  ∃ d attr p0 p1 p2,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1, p2] ∧ p0.borrow = true ∧ p1.borrow = true ∧
    ImpureType.ofExpr? p2.type = some .erased ∧
    ImpureType.ofExpr? d.type = some (.scalar .uint8)

/-- Unconditional `tablePrimitives` / `scalarPrimitives` meaning for `String.getUTF8Byte` on
every well-formed typed request (accepting both immediate and heap `Nat` positions and both
`.erased` and `.tagged` proof arguments via `Leaf Gone`). -/
theorem stringGetUTF8Byte_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : StringGetUTF8ByteTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ (b : UInt8), ∀ w,
      tablePrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none ∧
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none := by
  obtain ⟨hName, d, attr, p0, p1, p2, found, ext, _, ps, hB0, hB1, hT2, hRet⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have hPriv : q.publicIO = false := by
    rw [← io]; exact prog.priv q.name d found attr ext
  have hMode : q.resultMode = .owned := by
    have hM := (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found
    rw [← mode, hM, hName]; rfl
  have hRes : q.result = .scalar .uint8 := Option.some.inj (result.symm.trans hRet)
  have hPs : q.params = #[p0, p1, p2] := params.trans ps
  obtain ⟨hSzEq, hEach⟩ := Spec.RC.bindParams_typed bound
  rw [hPs] at hSzEq hEach
  have hSz : q.args.size = 3 := by simpa using hSzEq.symm
  obtain ⟨v0, v1, v2, hArgs⟩ : ∃ v0 v1 v2, q.args = #[v0, v1, v2] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp [Array.size_eq_length_toList, hL] at hSz
      | cons b l2 =>
        cases l2 with
        | nil => simp [Array.size_eq_length_toList, hL] at hSz
        | cons c l3 =>
          cases l3 with
          | nil => exact ⟨a, b, c, Array.toList_inj.mp (by simpa using hL)⟩
          | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  rw [hArgs] at hEach
  obtain ⟨t2, w2, hTy2, hChk2⟩ := hEach (p2, v2) (by simp)
  cases Option.some.inj (hT2.symm.trans hTy2)
  have hV2 := checkedValue_erased hChk2
  unfold Spec.Request.typed at typed
  rw [hName, hPriv, hArgs] at typed
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes, Spec.provedIndex, beq_self_eq_true,
    Bool.or_true, Bool.not_true] at typed
  obtain ⟨⟨_, hAll⟩, hRange⟩ := typed
  have hAdm01 : Spec.ArgType.admits h v0 .string = true ∧ Spec.ArgType.admits h v1 .nat = true := by
    change ([Spec.ArgType.string, .nat, .any].zip [v0, v1, v2]).all
      (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact ⟨hAll.1, hAll.2.1⟩
  obtain ⟨l, c, str, rfl, hCell, hObj⟩ :
      ∃ l c str, v0 = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .string str := by
    cases v0 with
    | object ov =>
      cases ov with
      | heap l =>
        simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm01
        cases hC : h[l]? with
        | none => rw [hC] at hAdm01; cases hAdm01.1
        | some c =>
          rw [hC] at hAdm01; dsimp only at hAdm01
          cases hO : c.object with
          | string str => exact ⟨l, c, str, rfl, hC, hO⟩
          | _ => rw [hO] at hAdm01; cases hAdm01.1
      | tagged _ _ => cases hAdm01.1
    | scalar _ | erased => cases hAdm01.1
  have hLiveL : Spec.LiveAt h l :=
    live l (.root (v := .object (.heap l)) (by rw [hArgs]; simp) rfl)
  obtain ⟨c', hCell', hCLive⟩ := hLiveL
  rw [hCell] at hCell'; cases hCell'
  obtain ⟨c1, idx, hCont1, hRead1⟩ := content_of_admits_nat hAdm01.2
    (fun l1 hp => live l1 (.root (by rw [hArgs]; simp) hp))
  have hIdxOf : Spec.indexOf h v1 = some idx := by
    cases v1 with
    | object ov =>
      cases ov with
      | tagged n hB =>
        simp only [content] at hCont1; cases hCont1
        simp only [Leaf.read] at hRead1; cases hRead1
        rfl
      | heap l1 =>
        simp only [content] at hCont1
        cases hC1 : h[l1]? with
        | none => simp [hC1] at hCont1
        | some cell1 =>
          simp only [hC1, Option.bind_eq_bind, Option.bind_some] at hCont1
          cases hIf1 : (cell1.live && isLeaf cell1.object) with
          | false => simp [hIf1] at hCont1
          | true =>
            simp only [hIf1, ↓reduceIte, Option.some.injEq] at hCont1
            subst hCont1
            cases hO1 : cell1.object <;> simp [hO1, Leaf.read] at hRead1
            subst hRead1
            cases cell1
            simp only at hO1 hC1
            subst hO1
            simp [Spec.indexOf, hC1]
    | scalar _ | erased => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm01
  cases c with
  | mk obj rc pers frz liveFlag =>
    simp only at hObj hCLive
    subst hObj; subst hCLive
    change Spec.inRange h [.object (.heap l), v1, v2] = true at hRange
    simp only [Spec.inRange, Spec.lengthOf, hCell, hIdxOf, decide_eq_true_eq] at hRange
    have hPosLt : (⟨idx⟩ : String.Pos.Raw) < str.rawEndPos := hRange
    have hIf : (if h : (⟨idx⟩ : String.Pos.Raw) < str.rawEndPos then
        some (str.getUTF8Byte ⟨idx⟩ h) else none) = some (str.getUTF8Byte ⟨idx⟩ hPosLt) := by
      split
      · rfl
      · contradiction
    have hReadPos : (Leaf.read c1 : Option String.Pos.Raw) = some ⟨idx⟩ := by
      change (Leaf.read c1 : Option Nat).map (fun x => (⟨x⟩ : String.Pos.Raw)) = some ⟨idx⟩
      rw [hRead1]; rfl
    have hCore : ∃ c2, allLent q.params q.args = true ∧
        contents h q.args = some [.leaf (.string str), c1, c2] ∧
        (leafTable q.name).bind (fun f => f [.leaf (.string str), c1, c2]) =
          some (.scalar (.uint8 (str.getUTF8Byte ⟨idx⟩ hPosLt))) := by
      rcases hV2 with hE | ⟨k, hB, hE⟩
      · subst hE
        refine ⟨.erased,
          by simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?],
          by unfold contents; rw [hArgs]; change [_, _, _].mapM (content h) = _; simp only [List.mapM_cons, List.mapM_nil, hCont1]; simp [content, hCell, isLeaf], ?_⟩
        rw [hName]
        change fn3? (fun (s : String) (p : String.Pos.Raw) (_ : Gone) =>
          if h : p < s.rawEndPos then some (s.getUTF8Byte p h) else none)
          [.leaf (.string str), c1, .erased] =
          some (.scalar (.uint8 (str.getUTF8Byte ⟨idx⟩ hPosLt)))
        unfold fn3?
        rw [show (Leaf.read (Content.leaf (.string str)) : Option String) = some str from rfl,
          hReadPos, show (Leaf.read Content.erased : Option Gone) = some {} from rfl]
        simp only [Bind.bind, Option.bind, pure]
        rw [hIf]; rfl
      · subst hE
        refine ⟨.tagged k hB,
          by simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?],
          by unfold contents; rw [hArgs]; change [_, _, _].mapM (content h) = _; simp only [List.mapM_cons, List.mapM_nil, hCont1]; simp [content, hCell, isLeaf], ?_⟩
        rw [hName]
        change fn3? (fun (s : String) (p : String.Pos.Raw) (_ : Gone) =>
          if h : p < s.rawEndPos then some (s.getUTF8Byte p h) else none)
          [.leaf (.string str), c1, .tagged k hB] =
          some (.scalar (.uint8 (str.getUTF8Byte ⟨idx⟩ hPosLt)))
        unfold fn3?
        rw [show (Leaf.read (Content.leaf (.string str)) : Option String) = some str from rfl,
          hReadPos, show (Leaf.read (Content.tagged k hB) : Option Gone) = some {} from rfl]
        simp only [Bind.bind, Option.bind, pure]
        rw [hIf]; rfl
    obtain ⟨c2, hLent, hCont, hTab⟩ := hCore
    refine ⟨str.getUTF8Byte ⟨idx⟩ hPosLt, fun w => ?_⟩
    have hS : scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (str.getUTF8Byte ⟨idx⟩ hPosLt))) h w none := by
      change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
      unfold leafMeaning
      simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
        Spec.ScalarValue.type]
      rfl
    have hNotArr : isArrayRead q.name = false := by rw [hName]; rfl
    exact ⟨by simp only [tablePrimitives, Contract.Primitives.select, hNotArr, Bool.false_eq_true,
      ↓reduceIte]; exact hS, hS⟩

/-- Complete unconditional `Served` proof over `tableHost` for `String.getUTF8Byte`. -/
theorem stringGetUTF8ByteServed : Served tablePrimitives tableHost StringGetUTF8ByteTyped where
  total w prog t wf typed live _ :=
    let ⟨_, eq⟩ := stringGetUTF8Byte_answers prog t wf typed live
    ⟨_, _, (eq w).1⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live mem vals ok := by
    obtain ⟨b, eq⟩ := stringGetUTF8Byte_answers prog t wf typed live
    rw [(eq w).1] at ok
    cases ok
    refine .inr ⟨lane (.uint8 b), s, am, ?_, Nat.le_refl _, .refl _, mem, lane_rel (.uint8 b),
      Nat.le_refl _, Nat.le_add_right _ _⟩
    have hIo : (m.metaOf q.name).publicIO = false := by
      obtain ⟨_, d, found, ext, _⟩ := wf
      exact prog.priv q.name d found _ ext
    have hNotArr : isArrayRead q.name = false := by rw [t.1]; rfl
    have hEq := scalar_target prog.priv wf live mem.heap vals (eq w).2
    simp only [scalarExternalTarget, withPublicHost, hIo, Bool.false_eq_true, ↓reduceIte] at hEq
    simp only [tableHost, hNotArr, Bool.false_eq_true, ↓reduceIte]
    exact hEq

/-- String-family internal helpers installed at `.stringOperationsAvailable` needed by
`String.getUTF8Byte` and `String.decodeChar`. -/
def stringInternalReadDeps : List FwFunction :=
  [ResidentString.expectedAllocationFunction,
   ResidentString.validateFunction,
   ResidentString.byteLengthFunction,
   ResidentString.utf8WidthFunction]

private theorem stringInternalReadDeps_invariants :
    ∀ f ∈ stringInternalReadDeps, ReadHelperInvariants f := by
  intro f hf
  simp only [stringInternalReadDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact stringExpectedAlloc_invariants
  · exact stringValidate_invariants
  · exact stringByteLength_invariants
  · exact stringUtf8Width_invariants

open private internalizeSelected from Fir.Wasm.Emit.ResidentString in
private theorem stringOpAvailable_installs_internalReadDeps {n : Name}
    (hDecl : n = ``String.getUTF8Byte ∨ n = ``String.decodeChar)
    {m out : FwModule} (hImp : HasExtImport n m)
    (ok : applyStep false .stringOperationsAvailable m = .ok out) :
    ∀ d ∈ stringInternalReadDeps, Rooted out.functions d := by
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
      rw [hNil] at hInDs; exact absurd hInDs (by simp)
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
      unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.keep fun _ _ => ?_ | dsimp only
      all_goals exact fun f hf => Array.mem_append_left _ (Array.mem_append_right _ hf)
    exact hP out ok'
  have hExpMem : ∃ g ∈ out.functions, g.name = ResidentString.expectedAllocationName :=
    ⟨ResidentString.expectedAllocationFunction,
      hHasInt _ (by simp [ResidentString.internalFunctions]), rfl⟩
  intro d hd
  simp only [stringInternalReadDeps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨⟨_, hHasInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩,
      stringExpectedAlloc_invariants.settled,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h),
      stringExpectedAlloc_invariants.helper, stringExpectedAlloc_invariants.real⟩
  · refine ⟨⟨_, hHasInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩,
      stringValidate_invariants.settled,
      calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_),
      stringValidate_invariants.helper, stringValidate_invariants.real⟩
    have hL : declCalls ResidentString.validateFunction.body =
        [ResidentString.expectedAllocationName] := rfl
    rw [hL, List.mem_singleton] at h; subst h; exact hExpMem
  · exact ⟨⟨_, hHasInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩,
      stringByteLength_invariants.settled,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h),
      stringByteLength_invariants.helper, stringByteLength_invariants.real⟩
  · exact ⟨⟨_, hHasInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩,
      stringUtf8Width_invariants.settled,
      calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h),
      stringUtf8Width_invariants.helper, stringUtf8Width_invariants.real⟩

private theorem steps_stringInternalReadDeps_rooted {n : Name}
    (hDecl : n = ``String.getUTF8Byte ∨ n = ``String.decodeChar)
    (steps : List ResidentLinker.Step) (light : ∀ s ∈ steps, isTailCallStep s = false) :
    ∀ {m out : FwModule}, applySteps false steps m = .ok out →
      ∀ pre post, steps = pre ++ .stringOperationsAvailable :: post →
      (∀ s ∈ pre, PreStringStep s) → HasExtImport n m →
      ∀ d ∈ stringInternalReadDeps, Rooted out.functions d := by
  have hSD : StringReadDecl n := by rcases hDecl with rfl | rfl <;> simp [StringReadDecl]
  induction steps with
  | nil => intro m out ok pre _ hEq _ _; cases pre <;> simp at hEq
  | cons s xs ih =>
    intro m out ok pre post hEq hPre hImp d hd
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have lightRest : ∀ t ∈ xs, isTailCallStep t = false := fun t ht => light t (List.mem_cons_of_mem s ht)
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hR := stringOpAvailable_installs_internalReadDeps hDecl hImp first d hd
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
      exact hR.next track.stay track.names
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hA := preStringStep_keeps_import hSD (hPre s (by simp)) hImp first
      exact ih lightRest rest pre' post rfl (fun t ht => hPre t (List.mem_cons_of_mem s ht)) hA d hd

private theorem planned_stringInternalReadDeps_rooted {n : Name}
    (hDecl : n = ``String.getUTF8Byte ∨ n = ``String.decodeChar)
    (k : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) {m out : FwModule},
      (∀ s ∈ pending, isTailCallStep s = false) →
      applyStepsPlanned k steps pending m = .ok out →
      (∀ pre post, pending.toList ++ steps = pre ++ .stringOperationsAvailable :: post →
        (∀ s ∈ pre, PreStringStep s) → HasExtImport n m →
        ∀ d ∈ stringInternalReadDeps, Rooted out.functions d) ∧
      ((∀ d ∈ stringInternalReadDeps, Rooted m.functions d) →
        ∀ d ∈ stringInternalReadDeps, Rooted out.functions d) := by
  have hSD : StringReadDecl n := by rcases hDecl with rfl | rfl <;> simp [StringReadDecl]
  have batchRoot : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → applyPersistentPlan xs a = .ok b →
      (∀ d ∈ stringInternalReadDeps, Rooted a.functions d) →
      ∀ d ∈ stringInternalReadDeps, Rooted b.functions d := by
    intro xs a b light ok hR d hd
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact hR d hd
    · exact plan_keeps_rooted r light (hR d hd)
  have batchInstall : ∀ {xs : Array ResidentLinker.Step} {a b : FwModule} {pre post},
      (∀ s ∈ xs, isTailCallStep s = false) →
      xs.toList = pre ++ .stringOperationsAvailable :: post →
      (∀ s ∈ pre, PreStringStep s) →
      applyPersistentPlan xs a = .ok b → HasExtImport n a →
      ∀ d ∈ stringInternalReadDeps, Rooted b.functions d := by
    intro xs a b pre post light hEq hPre ok hImp d hd
    rcases persistentPlan xs a b ok with ⟨hE, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by simp [Array.isEmpty_iff.mp hE]
      rw [hNil] at hEq; cases pre <;> cases hEq
    · exact plan_rooted_of_probe_local r light
        (steps_stringInternalReadDeps_rooted hDecl xs.toList (fun s hs => light s (by simpa using hs))
          r.steps pre post hEq hPre hImp d hd)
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
      have hTailKeep : (∀ d ∈ stringInternalReadDeps, Rooted a.functions d) →
          ∀ d ∈ stringInternalReadDeps, Rooted (helperTailCalls k a).functions d := fun hR d hd =>
        (tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k a).roots d (hR d hd)
      refine ⟨?_, fun hR => ihK (hTailKeep (batchRoot light first hR))⟩
      intro pre post hEq hPre hImp
      rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
      · exact ihK (hTailKeep (batchInstall light hPend hPre first hImp))
      · cases pre2 with
        | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; obtain ⟨rfl, _⟩ := hTailEq; simp [isTailCallStep] at hTail
        | cons s0 pre2' =>
          simp only [List.cons_append, List.cons.injEq] at hTailEq
          obtain ⟨rfl, hXs⟩ := hTailEq
          have hPrePend : ∀ t ∈ pending, PreStringStep t := fun t ht =>
            hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
          have hImpA := applyPersistentPlan_keeps_import hSD light hPrePend hImp first
          exact ihI pre2' post (by simpa using hXs)
            (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem s ht))) hImpA
    · split at ok
      · next plain mat =>
        have hCache : s = .cacheSets := by
          cases s <;> simp [isTailCallStep, requiresMaterializedBodies] at plain mat ⊢
        subst hCache
        obtain ⟨a, first, rest⟩ := bind_ok ok
        obtain ⟨b, second, run⟩ := bind_ok rest
        obtain ⟨ihI, ihK⟩ := ih #[] (by simp) run
        have hCacheKeep : (∀ d ∈ stringInternalReadDeps, Rooted a.functions d) →
            ∀ d ∈ stringInternalReadDeps, Rooted b.functions d := by
          intro hR d hd
          have hSteps : applySteps false [.cacheSets] a = .ok b := by rw [applySteps, second]; rfl
          have track := steps_track (W := fun _ => False) [.cacheSets]
            (fun t ht => ⟨by rw [List.mem_singleton.mp ht]; rfl, fun _ x => x.elim⟩) a b hSteps
          exact (hR d hd).next track.stay track.names
        refine ⟨?_, fun hR => ihK (hCacheKeep (batchRoot light first hR))⟩
        intro pre post hEq hPre hImp
        rcases splitList hEq with ⟨pre1, post1, hPend, rfl⟩ | ⟨pre2, rfl, hTailEq⟩
        · exact ihK (hCacheKeep (batchInstall light hPend hPre first hImp))
        · cases pre2 with
          | nil => simp only [List.nil_append, List.cons.injEq] at hTailEq; cases hTailEq.1
          | cons s0 pre2' =>
            simp only [List.cons_append, List.cons.injEq] at hTailEq
            obtain ⟨rfl, hXs⟩ := hTailEq
            have hPrePend : ∀ t ∈ pending, PreStringStep t := fun t ht =>
              hPre t (List.mem_append_left _ (Array.mem_toList_iff.mpr ht))
            have hImpA := applyPersistentPlan_keeps_import hSD light hPrePend hImp first
            have hImpB := preStringStep_keeps_import hSD
              (hPre .cacheSets (List.mem_append_right _ (by simp))) hImpA second
            exact ihI pre2' post (by simpa using hXs)
              (fun t ht => hPre t (List.mem_append_right _ (List.mem_cons_of_mem .cacheSets ht))) hImpB
      · next plain _ =>
        have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
          simp [List.append_assoc]
        have lightPush : ∀ t ∈ pending.push s, isTailCallStep t = false := by
          intro t ht
          rcases Array.mem_push.mp ht with ht | rfl
          · exact light t ht
          · simpa using plain
        obtain ⟨ihI, ihK⟩ := ih (pending.push s) lightPush ok
        exact ⟨fun pre post hEq hPre hImp => ihI pre post (hPush.trans hEq) hPre hImp, ihK⟩

/-- Shared compiled dependency shipping for both `String.getUTF8Byte` (`stringGetUTF8ByteDeps`)
and `String.decodeChar` (`stringDecodeCharDeps`). -/
theorem compiled_stringNatRead_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {nm : Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external nm)
    (hDecl : nm = ``String.getUTF8Byte ∨ nm = ``String.decodeChar) :
    Kept art.linked.functions (stringInternalReadDeps ++ numericReadDeps) := by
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
  refine kept_of_linked_rooted compiled ?_ ?_
  · intro u hu
    rcases List.mem_append.mp hu with hS | hN
    · exact stringInternalReadDeps_invariants u hS
    · exact numericReadDeps_invariants u hN
  · intro p lMod s x d hInst hFront hSteps _ u hu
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
    rcases List.mem_append.mp hu with hS | hN
    · exact (planned_stringInternalReadDeps_rooted hDecl s.functions.size _ #[] (by simp) hSteps).1
        _ _ (by simpa using hSplitStr) hPreAll hImpS u hS
    · exact (planned_numericReadDeps_rooted s.functions.size _ #[] (by simp) hSteps).1
        _ _ (by simpa using hSplitNum) u hN

theorem compiled_stringGetUTF8Byte_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external ``String.getUTF8Byte) :
    Kept art.linked.functions stringGetUTF8ByteDeps := by
  have hAll := compiled_stringNatRead_kept_deps compiled srcAt key (.inl rfl)
  intro u hu there
  apply hAll u _ there
  simp only [stringGetUTF8ByteDeps, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stringInternalReadDeps, numericReadDeps]

/-- Complete `HelperInstalled` for `String.getUTF8Byte` over `closedApplicationAvailablePolicy`. -/
def stringGetUTF8ByteInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ StringGetUTF8ByteOwn n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringGetUTF8ByteOwn n ∧
        p = [.call (.declaration ResidentString.getUTF8ByteFunction.name)] ∧
        fs = [ResidentString.getUTF8ByteFunction]) :=
  .of_steps NumericReadBeforeTarget (fun _ _ _ => True) numericReadBeforeTarget_invariant (fun _ => .any)
    (fun ok install front => ⟨numericReadBeforeTarget_start ok install front, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hOwn⟩ s nc light ss m out ready run
      rw [StringGetUTF8ByteOwn] at hOwn; subst hOwn
      have hNoStr1 : s ≠ .stringOperations := (ready.1 s (by simp)).2
      have hSD : StringReadDecl ``String.getUTF8Byte := by simp [StringReadDecl]
      have mkSame : Slots ``String.getUTF8Byte ``String.getUTF8Byte m.functions out.functions →
          StepAt (fun p fs => ∃ k, CallTarget.declaration ``String.getUTF8Byte = CallTarget.declaration k ∧
            StringGetUTF8ByteOwn k ∧ p = [.call (.declaration ResidentString.getUTF8ByteFunction.name)] ∧
            fs = [ResidentString.getUTF8ByteFunction]) (.declaration ``String.getUTF8Byte) m out := fun rows => by
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      by_cases hS2 : s = .stringOperationsAvailable
      · rcases stringRead_step_installs (.inr hS2) hSD run with hId | ⟨hHas, hSl⟩
        · exact mkSame hId
        · have hNumM : HasNumericReadNames m := by
            rcases ready.2 with hIn | ⟨pre, post, hEq, _, hNoStr⟩
            · exact hIn
            · subst hS2
              cases pre with
              | nil => simp at hEq
              | cons p0 pre' =>
                simp only [List.cons_append, List.cons.injEq] at hEq
                exact absurd (hEq.1 ▸ List.mem_cons_self) hNoStr
          have hNumOut : HasNumericReadNames out :=
            ⟨applyStep_keeps_name light hNumM.1 run, applyStep_keeps_name light hNumM.2.1 run,
             applyStep_keeps_name light hNumM.2.2 run⟩
          have hMem : ∀ d ∈ stringReadHelpers ``String.getUTF8Byte, ∃ g ∈ out.functions, g.name = d.name :=
            fun d hd => let ⟨g, hG, hSame⟩ := hHas d hd; ⟨g, hG, hSame.name⟩
          have hRoot : Rooted out.functions ResidentString.getUTF8ByteFunction := by
            refine ⟨hHas ResidentString.getUTF8ByteFunction (by simp [stringReadHelpers]),
              stringGetUTF8Byte_invariants.settled, ?_,
              stringGetUTF8Byte_invariants.helper, stringGetUTF8Byte_invariants.real⟩
            refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
            have hL : declCalls ResidentString.getUTF8ByteFunction.body =
                [ResidentString.validateName, ResidentNumeric.validateNaturalName,
                 ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
                 ResidentString.byteLengthName] := rfl
            rw [hL] at h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl
            · exact hMem ResidentString.validateFunction (by simp [stringReadHelpers])
            · exact hNumOut.1
            · exact hNumOut.2.1
            · exact hNumOut.2.2
            · exact hMem ResidentString.byteLengthFunction (by simp [stringReadHelpers])
          change Slots ``String.getUTF8Byte ResidentString.getUTF8ByteFunction.name m.functions out.functions at hSl
          refine ⟨_, .inr ⟨[ResidentString.getUTF8ByteFunction], ⟨``String.getUTF8Byte, rfl, rfl, rfl, rfl⟩,
            by simpa using hRoot, by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          exact ⟨g, there, (slot cells).2⟩
      · exact mkSame (stringRead_other_step_slots_id nc light hNoStr1 hS2 hSD run))
    (by rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl⟩ _ there; exact there _ rfl)

/-- Complete `Operates` for `String.getUTF8Byte` against `tableHost`. -/
theorem stringGetUTF8ByteOperates :
    Operates tableHost (fun m t => ∃ n, t = .declaration n ∧ StringGetUTF8ByteTyped m n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringGetUTF8ByteOwn n ∧
        p = [.call (.declaration ResidentString.getUTF8ByteFunction.name)] ∧
        fs = [ResidentString.getUTF8ByteFunction])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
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
  rw [StringGetUTF8ByteOwn] at hOwn; subst hOwn
  obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
  have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
  refine mode.lift at_ hostAt ?_
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved ResidentString.getUTF8ByteFunction (by simp) ⟨k, mem, eq'⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move stringGetUTF8Byte_invariants.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨_, decl, attr, _, _, _, found, ext, notPanic, _, _, _, _, hRet⟩ := typed
  have hOrd := ordinaryExternalImport_of_uint8 (l := l) site.program site.compiled site.imports
    found ext notPanic hRet
  have hIo : (mod.metaOf ``String.getUTF8Byte).publicIO = false :=
    site.program.priv ``String.getUTF8Byte decl found attr ext
  have hKept : Kept art.linked.functions stringGetUTF8ByteDeps :=
    compiled_stringGetUTF8Byte_kept_deps site.compiled srcAt key
  have op : ScalarHelperOperation (seen art hosted) hosted (typedTarget mod tables (tableHost mod))
      ``String.getUTF8Byte l ResidentString.getUTF8ByteFunction :=
    retarget (scalarTarget_agrees_canonicalNatLive (n := ``String.getUTF8Byte) rfl hIo)
      (stringGetUTF8Byte_operation (mod := mod) (art := seen art hosted) (hosted := hosted) (l := l)
        hKept hOrd)
  exact op site.bytes rfl site.resolved row orig at_ key same adapt func site.frontier store.scalar

/-- Complete `HelperEntry tablePrimitives tableHost` for `String.getUTF8Byte`. -/
noncomputable def stringGetUTF8ByteEntryHost : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ StringGetUTF8ByteTyped m n
  owns t := ∃ n, t = .declaration n ∧ StringGetUTF8ByteOwn n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.1⟩
  make _ t p fs := ∃ n, t = .declaration n ∧ StringGetUTF8ByteOwn n ∧
    p = [.call (.declaration ResidentString.getUTF8ByteFunction.name)] ∧
    fs = [ResidentString.getUTF8ByteFunction]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro _ _ ⟨_, eq, h, _⟩ ⟨s, hs⟩; cases eq; rw [h] at hs; cases hs
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, _, _, found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact stringGetUTF8Byte_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro _ _ _ _ _ _ _ w prog ⟨_, eq, t⟩; cases eq; exact stringGetUTF8ByteServed.total w prog t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ prog ⟨_, eq, t⟩; cases eq; exact stringGetUTF8ByteServed.related prog t }
  installed := stringGetUTF8ByteInstalled
  operates := stringGetUTF8ByteOperates

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn`** for `String.getUTF8Byte`. -/
noncomputable def stringGetUTF8ByteEntry : HelperEntry tablePrimitives tableHostIn :=
  stringGetUTF8ByteEntryHost.released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) fun w p ⟨_, eq, t⟩ wf typed live => by
    cases eq
    obtain ⟨b, hEq⟩ := stringGetUTF8Byte_answers p t wf typed live
    exact .inr ⟨_, (hEq w).1⟩

/-- **Combined unconditional `HelperEntry tablePrimitives tableHostIn`** uniting
`ByteArray.get` and `String.getUTF8Byte` (zero argument conditions in `covers`). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  byteArrayGetEntry.union stringGetUTF8ByteEntry (by
    rintro t ⟨n1, rfl, h1⟩ ⟨n2, hEq, h2⟩
    cases hEq
    rw [ByteArrayGetOwn] at h1
    rw [StringGetUTF8ByteOwn] at h2
    exact absurd (h1.symm.trans h2) (by decide))

/-! ## Section 5: `String.decodeChar` (`installed`, `operates`, and Mechanized `¬Served` Witness) -/

def StringDecodeCharOwn (n : Name) : Prop := n = ``String.decodeChar

/-- Signature-only typing predicate for `String.decodeChar`. -/
def StringDecodeCharTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``String.decodeChar ∧
  ∃ d attr p0 p1 p2,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1, p2] ∧ p0.borrow = true ∧ p1.borrow = true ∧
    ImpureType.ofExpr? p2.type = some .erased ∧
    ImpureType.ofExpr? d.type = some (.scalar .uint32)

theorem compiled_stringDecodeChar_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external ``String.decodeChar) :
    Kept art.linked.functions stringDecodeCharDeps := by
  have hAll := compiled_stringNatRead_kept_deps compiled srcAt key (.inr rfl)
  intro u hu there
  apply hAll u _ there
  simp only [stringDecodeCharDeps, stringGetUTF8ByteDeps, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stringInternalReadDeps, numericReadDeps]

set_option maxRecDepth 2048 in
/-- Complete `HelperInstalled` for `String.decodeChar` over `closedApplicationAvailablePolicy`. -/
def stringDecodeCharInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ StringDecodeCharOwn n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringDecodeCharOwn n ∧
        p = [.call (.declaration ResidentString.decodeCharFunction.name)] ∧
        fs = [ResidentString.decodeCharFunction]) :=
  .of_steps NumericReadBeforeTarget (fun _ _ _ => True) numericReadBeforeTarget_invariant (fun _ => .any)
    (fun ok install front => ⟨numericReadBeforeTarget_start ok install front, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hOwn⟩ s nc light ss m out ready run
      rw [StringDecodeCharOwn] at hOwn; subst hOwn
      have hNoStr1 : s ≠ .stringOperations := (ready.1 s (by simp)).2
      have hSD : StringReadDecl ``String.decodeChar := by simp [StringReadDecl]
      have mkSame : Slots ``String.decodeChar ``String.decodeChar m.functions out.functions →
          StepAt (fun p fs => ∃ k, CallTarget.declaration ``String.decodeChar = CallTarget.declaration k ∧
            StringDecodeCharOwn k ∧ p = [.call (.declaration ResidentString.decodeCharFunction.name)] ∧
            fs = [ResidentString.decodeCharFunction]) (.declaration ``String.decodeChar) m out := fun rows => by
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      by_cases hS2 : s = .stringOperationsAvailable
      · rcases stringRead_step_installs (.inr hS2) hSD run with hId | ⟨hHas, hSl⟩
        · exact mkSame hId
        · have hNumM : HasNumericReadNames m := by
            rcases ready.2 with hIn | ⟨pre, post, hEq, _, hNoStr⟩
            · exact hIn
            · subst hS2
              cases pre with
              | nil => simp at hEq
              | cons p0 pre' =>
                simp only [List.cons_append, List.cons.injEq] at hEq
                exact absurd (hEq.1 ▸ List.mem_cons_self) hNoStr
          have hNumOut : HasNumericReadNames out :=
            ⟨applyStep_keeps_name light hNumM.1 run, applyStep_keeps_name light hNumM.2.1 run,
             applyStep_keeps_name light hNumM.2.2 run⟩
          have hMem : ∀ d ∈ stringReadHelpers ``String.decodeChar, ∃ g ∈ out.functions, g.name = d.name :=
            fun d hd => let ⟨g, hG, hSame⟩ := hHas d hd; ⟨g, hG, hSame.name⟩
          have hRoot : Rooted out.functions ResidentString.decodeCharFunction := by
            refine ⟨hHas ResidentString.decodeCharFunction (by simp [stringReadHelpers]),
              stringDecodeChar_invariants.settled, ?_,
              stringDecodeChar_invariants.helper, stringDecodeChar_invariants.real⟩
            refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
            have hL : declCalls ResidentString.decodeCharFunction.body =
                [ResidentString.validateName, ResidentNumeric.validateNaturalName,
                 ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
                 ResidentString.byteLengthName, ResidentString.utf8WidthName] := rfl
            rw [hL] at h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hMem ResidentString.validateFunction (by simp [stringReadHelpers])
            · exact hNumOut.1
            · exact hNumOut.2.1
            · exact hNumOut.2.2
            · exact hMem ResidentString.byteLengthFunction (by simp [stringReadHelpers])
            · exact hMem ResidentString.utf8WidthFunction (by simp [stringReadHelpers])
          change Slots ``String.decodeChar ResidentString.decodeCharFunction.name m.functions out.functions at hSl
          refine ⟨_, .inr ⟨[ResidentString.decodeCharFunction], ⟨``String.decodeChar, rfl, rfl, rfl, rfl⟩,
            by simpa using hRoot, by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          exact ⟨g, there, (slot cells).2⟩
      · exact mkSame (stringRead_other_step_slots_id nc light hNoStr1 hS2 hSD run))
    (by rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl⟩ _ there; exact there _ rfl)

/-- Complete `Operates` for `String.decodeChar` against `tableHost`. -/
theorem stringDecodeCharOperates :
    Operates tableHost (fun m t => ∃ n, t = .declaration n ∧ StringDecodeCharTyped m n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringDecodeCharOwn n ∧
        p = [.call (.declaration ResidentString.decodeCharFunction.name)] ∧
        fs = [ResidentString.decodeCharFunction])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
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
  rw [StringDecodeCharOwn] at hOwn; subst hOwn
  obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
  have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
  refine mode.lift at_ hostAt ?_
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved ResidentString.decodeCharFunction (by simp) ⟨k, mem, eq'⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move stringDecodeChar_invariants.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨_, decl, attr, _, _, _, found, ext, notPanic, _, _, _, _, hRet⟩ := typed
  have hOrd := ordinaryExternalImport_of_uint32 (l := l) site.program site.compiled site.imports
    found ext notPanic hRet
  have hIo : (mod.metaOf ``String.decodeChar).publicIO = false :=
    site.program.priv ``String.decodeChar decl found attr ext
  have hKept : Kept art.linked.functions stringDecodeCharDeps :=
    compiled_stringDecodeChar_kept_deps site.compiled srcAt key
  have op : ScalarHelperOperation (seen art hosted) hosted (typedTarget mod tables (tableHost mod))
      ``String.decodeChar l ResidentString.decodeCharFunction :=
    retarget (scalarTarget_agrees_canonicalNatLive (n := ``String.decodeChar) rfl hIo)
      (stringDecodeChar_operation (mod := mod) (art := seen art hosted) (hosted := hosted) (l := l)
        hKept hOrd)
  exact op site.bytes rfl site.resolved row orig at_ key same adapt func site.frontier store.scalar

/-- Complete `Operates` for `String.decodeChar` against `tableHostIn` (since `String.decodeChar`
returns a `UInt32` scalar and never allocates, `tableHostIn` agrees identically with `tableHost`). -/
theorem stringDecodeCharOperatesIn :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ StringDecodeCharTyped m n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringDecodeCharOwn n ∧
        p = [.call (.declaration ResidentString.decodeCharFunction.name)] ∧
        fs = [ResidentString.decodeCharFunction])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have key : row.key = .external nm := by
    have eq : targetOf art.source row = .declaration nm := eq
    unfold targetOf at eq
    split at eq
    · next k => cases eq; exact k
    · cases eq
  have hNm : nm = ``String.decodeChar := typed.1
  subst hNm
  obtain ⟨types, kind?, hostRow, _, _, _, hostAt, fn⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
  have hostAt' : hosts.env.funcs[l]? = some hostRow.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
  have shape : ∃ o : ExternalOperation, o.name = ``String.decodeChar ∧
      (hostRow.function = externalVoidFn o ∨ ∃ k, hostRow.function = externalFn o k) := by
    cases kind? with
    | none => exact ⟨_, rfl, .inl fn⟩
    | some k => exact ⟨_, rfl, .inr ⟨k, fn⟩⟩
  obtain ⟨o, named, shape⟩ := shape
  refine Operation.move (one := typedTarget mod tables (tableHost mod)) store mode ?_ at_ hostAt' shape
    fun store' mode' => stringDecodeCharOperates site orig at_ ⟨``String.decodeChar, eq, typed⟩ made moved clean hit store' mode'
  intro a b _ args w
  left
  rw [named]
  by_cases here : TypedCall mod tables ``String.decodeChar args a.host.runtime.heap
  · simp only [typedTarget, here, ↓reduceIte]
    have hSame : tableHostIn mod ``String.decodeChar args a.host.runtime.heap w =
        tableHost mod ``String.decodeChar args a.host.runtime.heap w := by
      obtain ⟨_, decl, attr, _, _, _, found, ext, _, _, _, _, _, _⟩ := typed
      have hIo : (mod.metaOf ``String.decodeChar).publicIO = false :=
        site.program.priv ``String.decodeChar decl found attr ext
      simp only [tableHostIn, tableHost, show isArrayRead ``String.decodeChar = false from rfl,
        Bool.false_eq_true, ↓reduceIte, leafHostIn, leafHost]
      cases mod.program.findDecl? ``String.decodeChar with
      | none => rfl
      | some d' =>
        dsimp only
        split
        · cases contentsAt a.host.runtime.heap d'.params args with
          | none => rfl
          | some cs =>
            simp only [Option.bind_some]
            cases hTbl : scalarTable ``String.decodeChar cs with
            | none => rfl
            | some res =>
              dsimp only
              split
              · have hNonLeaf : ∀ o, res ≠ .leaf o := by
                  intro o
                  change (fn3? fun (s : String) (i : Nat) (_ : Gone) =>
                    if h : (s.toByteArray.utf8DecodeChar? i).isSome = true then some (s.decodeChar i h) else none) cs =
                    some res at hTbl
                  match cs with
                  | [c0, c1, c2] =>
                    unfold fn3? at hTbl
                    cases h0 : (Leaf.read c0 : Option String) with
                    | none => simp [h0] at hTbl
                    | some s =>
                      cases h1 : (Leaf.read c1 : Option Nat) with
                      | none => simp [h0, h1] at hTbl
                      | some i =>
                        cases h2 : (Leaf.read c2 : Option Gone) with
                        | none => simp [h0, h1, h2] at hTbl
                        | some _ =>
                          simp only [h0, h1, h2, Bind.bind, Option.bind] at hTbl
                          split at hTbl
                          · cases hTbl
                          · cases hTbl; intro hE; cases hE
                  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl
                cases res with
                | leaf o => exact absurd rfl (hNonLeaf o)
                | erased | scalar _ | tagged _ _ => rfl
              · rfl
        · rfl
    exact hSame
  · simp only [typedTarget, here, ↓reduceIte]

/-! ### Mechanized `¬Served.total` counterexample for `String.decodeChar` -/

private def decodeCharParams : Array Spec.Param :=
  #[⟨⟨.num `x 0⟩, `s, LCNF.ImpureType.object, true⟩,
    ⟨⟨.num `x 1⟩, `i, LCNF.ImpureType.tobject, true⟩,
    ⟨⟨.num `x 2⟩, `h, LCNF.ImpureType.erased, false⟩]

private def decodeCharWitnessProgram : ImpureProgram :=
  ⟨#[{ name := `main, params := #[⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.uint32, false⟩], levelParams := [],
       type := LCNF.ImpureType.uint32, inlineAttr? := none,
       value := .code (.return ⟨.num `x 0⟩) },
     { name := ``String.decodeChar, params := decodeCharParams, levelParams := [],
       type := LCNF.ImpureType.uint32, inlineAttr? := none,
       value := .extern ⟨[]⟩ }]⟩

private def decodeCharWitnessMod : Spec.Module :=
  Spec.Module.ofProgram decodeCharWitnessProgram fun n =>
    { initClass := .regular, publicIO := n != ``String.decodeChar }

private theorem decodeCharWitness_wf : Spec.checkModule .bits32 decodeCharWitnessMod = true := by
  cbv

private theorem decodeCharWitness_accepted : Accepted decodeCharWitnessMod `main := by
  refine .of_tier1 ?_ (by decide +kernel)
  unfold Spec.checkTier1Ownership
  rw [Spec.checkWith, decodeCharWitness_wf]
  have hChk : (match Spec.RC.certify true .bits32 decodeCharWitnessMod `main with
      | .ok _ => true | .error _ => false) = true := by decide +kernel
  cases h : Spec.RC.certify true .bits32 decodeCharWitnessMod `main with
  | ok _ => simp
  | error _ => simp [h] at hChk

private theorem decodeCharWitness_priv : PrivateScalarImports decodeCharWitnessMod := by
  intro f d found attr ext
  have hMem : d ∈ decodeCharWitnessProgram.decls := Array.mem_of_find?_eq_some found
  have hNm : d.name = f := by simpa [Program.findDecl?] using Array.find?_some found
  subst f
  simp [decodeCharWitnessProgram, Array.mem_def] at hMem
  rcases hMem with rfl | rfl
  · cases ext
  · rfl

private theorem decodeCharWitness_typed :
    StringDecodeCharTyped decodeCharWitnessMod ``String.decodeChar := by
  refine ⟨rfl, decodeCharWitnessProgram.decls[1]!, ⟨[]⟩,
    decodeCharParams[0]!, decodeCharParams[1]!, decodeCharParams[2]!, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [decodeCharWitnessMod, Spec.Module.ofProgram, Program.findDecl?, decodeCharWitnessProgram]

private theorem memRel_initial (tables : ClosureTables) :
    MemRel true tables #[] MemoryState.initial AddrMap.empty := by
  refine ⟨HeapRel.initial, Blocks.none, ?_, ?_⟩
  · exact ⟨Nat.zero_le _, fun _ _ _ _ cell => by simp at cell⟩
  · exact fun _ _ _ _ cell => by simp at cell

/-- **Mechanized counterexample to `Served.total` for `String.decodeChar`:**
there exist an accepted module (`decodeCharWitnessMod`), a valid `MemRel true` heap containing
the live empty string `""` at location `0`, and a well-formed typed live request `q` calling
`String.decodeChar "" 0 _` (which satisfies `q.typed h = true` because
`Spec.provedIndex ``String.decodeChar = false` and `Spec.argTypes` only checks `[.string, .nat, .any]`),
yet `tablePrimitives.meaning q h 0 = .refuse "unsupported arguments"` because
`("".toByteArray.utf8DecodeChar? 0).isSome = false`. -/
theorem stringDecodeChar_refused_on_empty_string :
    ∃ (m : Spec.Module) (entry : Name) (tables : ClosureTables)
      (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap),
      ProgramFacts m entry ∧
      StringDecodeCharTyped m q.name ∧
      q.wellFormed m ∧
      q.typed h = true ∧
      LiveArgs h q.args ∧
      MemRel true tables h s am ∧
      tablePrimitives.meaning q h 0 = .refuse "unsupported arguments" := by
  let tables : ClosureTables := { dispatch := #[], descriptors := #[], shapes := [] }
  have hInit : MemRel true tables #[] MemoryState.initial AddrMap.empty := memRel_initial tables
  have hFresh : Fresh tables AddrMap.empty (#[] : Spec.Heap .bits32).size
      (cellBytes (.string "")) (.string "") (allocateLeaf · (.string "")) :=
    leaf_fresh tables AddrMap.empty 0 (by simp [answerable, isLeaf])
  have hCharge : cellBytes (.string "") ≤ objectBytes (.string "") + 0 := by decide
  have hPlace := hFresh.place (extra := 0) (what := "empty string") hInit hCharge 0
  rcases hPlace with ⟨_, _, hOverflow⟩ | ⟨s1, a1, _, _, hMem1, _, _, _⟩
  · exfalso
    have h1 : heapBytes (#[] : Spec.Heap .bits32) = 0 := rfl
    have h2 : heapBytes (Spec.alloc (#[] : Spec.Heap .bits32) (.string "")).1 = objectBytes (.string "") := by
      rw [heapBytes_alloc]; simp [h1]
    rw [h1, h2] at hOverflow
    have hCur : MemoryState.initial.heapCursor = heapBase := rfl
    have hObjB : objectBytes (.string "") = 56 := by decide
    rw [hCur, hObjB] at hOverflow
    simp only [wordModulus, heapBase] at hOverflow
    omega
  · let h1 : Spec.Heap .bits32 := (Spec.alloc (#[] : Spec.Heap .bits32) (.string "")).1
    let q : Spec.Request .bits32 := {
      name := ``String.decodeChar
      params := decodeCharParams
      result := .scalar .uint32
      args := #[.object (.heap 0), .object (.tagged 0 (by decide)), .erased]
      publicIO := false
      attr := ⟨[]⟩
      resultMode := .owned }
    have hWf : q.wellFormed decodeCharWitnessMod := by
      refine ⟨rfl, decodeCharWitnessProgram.decls[1]!, ?_, rfl, rfl, rfl, rfl, rfl,
        [(⟨.num `x 2⟩, .erased), (⟨.num `x 1⟩, .object (.tagged 0 (by decide))),
         (⟨.num `x 0⟩, .object (.heap 0))], ?_⟩
      · simp [q, decodeCharWitnessMod, Spec.Module.ofProgram, Program.findDecl?, decodeCharWitnessProgram]
      · rfl
    have hTyped : q.typed h1 = true := by
      simp [q, h1, Spec.alloc, Spec.Request.typed, Spec.argTypes, Spec.provedIndex,
        Spec.ArgType.admits, Spec.ArgType.admits.kind]
    have hLive : LiveArgs h1 q.args := by
      intro l hReach
      have hEq0 : l = 0 := by
        induction hReach with
        | root hMem hPt =>
          simp [q] at hMem
          rcases hMem with rfl | rfl | rfl
          · cases hPt; rfl
          · cases hPt
          · cases hPt
        | field _ hAt _ hInF _ ih =>
          subst ih
          simp [h1, Spec.alloc] at hAt
          subst hAt
          simp [Spec.HeapObject.fields] at hInF
      subst hEq0
      exact ⟨{ object := .string "" }, by simp [h1, Spec.alloc], rfl⟩
    have hRefuse : tablePrimitives.meaning q h1 0 = .refuse "unsupported arguments" := by
      simp only [tablePrimitives, Contract.Primitives.select,
        show isArrayRead q.name = false from rfl, Bool.false_eq_true, ↓reduceIte]
      change leafMeaning (fun args => do (← leafTable ``String.decodeChar) args) q h1 0 = _
      unfold leafMeaning
      have hLent : allLent q.params q.args = true := by
        simp [allLent, q, decodeCharParams, Spec.Value.loc?]
      have hCont : contents h1 q.args =
          some [.leaf (.string ""), .tagged 0 (by decide), .erased] := by
        simp [contents, q, h1, Spec.alloc, content, isLeaf]
      have hNone : (leafTable ``String.decodeChar).bind
          (fun f => f [.leaf (.string ""), .tagged 0 (by decide), .erased]) = none := by
        change fn3? (fun (s : String) (i : Nat) (_ : Gone) =>
          if h : (s.toByteArray.utf8DecodeChar? i).isSome = true then some (s.decodeChar i h) else none)
          [.leaf (.string ""), .tagged 0 (by decide), .erased] = none
        have hNoDec : ByteArray.empty.utf8DecodeChar? 0 = none := by decide
        simp [fn3?, Leaf.read, hNoDec]
      simp [q, hLent, hCont, hNone,
        show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]
    exact ⟨decodeCharWitnessMod, `main, tables, q, h1, s1, AddrMap.empty.extend 0 a1,
      ⟨decodeCharWitness_accepted, decodeCharWitness_priv⟩, decodeCharWitness_typed,
      hWf, hTyped, hLive, hMem1, hRefuse⟩

/-- **`String.decodeChar` is NOT `Served` over `tableHost`** under signature-only `StringDecodeCharTyped`,
because `Spec.Request.typed` does not enforce UTF-8 boundary validity (`utf8DecodeChar?.isSome`). -/
theorem stringDecodeChar_not_served_host :
    ¬ Served tablePrimitives tableHost StringDecodeCharTyped := by
  intro hServed
  obtain ⟨m, entry, tables, q, h, s, am, prog, hT, hWf, hTyped, hLive, hMem, hRefuse⟩ :=
    stringDecodeChar_refused_on_empty_string
  obtain ⟨v, h', hOk⟩ := hServed.total 0 prog hT hWf hTyped hLive hMem
  rw [hRefuse] at hOk
  cases hOk

/-- **`String.decodeChar` is NOT `Served` over `tableHostIn`** under signature-only `StringDecodeCharTyped`. -/
theorem stringDecodeChar_not_served_hostIn :
    ¬ Served tablePrimitives tableHostIn StringDecodeCharTyped := by
  intro hServed
  obtain ⟨m, entry, tables, q, h, s, am, prog, hT, hWf, hTyped, hLive, hMem, hRefuse⟩ :=
    stringDecodeChar_refused_on_empty_string
  obtain ⟨v, h', hOk⟩ := hServed.total 0 prog hT hWf hTyped hLive hMem
  rw [hRefuse] at hOk
  cases hOk

end FirTalos.Linking.Joint.ByteArraySizeAndReads
