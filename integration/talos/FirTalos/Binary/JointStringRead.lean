import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.StringReadContractAll

/-!
# Zero-Position Non-Allocating `String` / `ByteArray` Read Entries for the Joint Table

Constructs complete `HelperEntry tablePrimitives tableHost` rows for the unconditional
non-allocating zero-position `String` and `ByteArray` read externals — with **zero**
argument conditions in `covers` — and combines them with `Fixed.entry` and `ArrayRead.entry`
via `HelperEntry.union`:

1. **`stringCmpEntry` (`String.compare`, `String.decEq`, `String.decidableLT`)**:
   - Signature-only `StringCmpTyped` (no argument conditions).
   - `Served`: `StringReadContract.stringPair_typed_meaning` + `scalar_target`.
   - `Installed`: all non-cache, non-tail steps via `LinkerStringRead.stringRead_step_installs`
     and `LinkerStringRead.stringRead_other_step_slots_id`.
   - `Operates`: proves `compiled_stringCmp_kept_deps` (any `String.{compare,decEq,decidableLT}`
     external import in `art.source` survives the 27 pre-string steps of
     `closedApplicationAvailablePolicy`, forcing `.stringOperationsAvailable` to install all
     of `stringCmpAll n` and keeping `stringCompareDeps`/`stringDecisionDeps` intact in
     `art.linked`), then applies `stringCompare_operation` / `stringDecEq_operation` /
     `stringDecidableLT_operation` + `JointHelpers.retarget`.
2. **`byteArrayUgetEntry` (`ByteArray.uget`)**:
   - Signature-only `ByteArrayUgetTyped` (no argument conditions).
   - `Served`: `byteArrayUgetServed` via `Leaf Gone` accepting both `.erased` and `.tagged`
     proof arguments admitted by `Spec.checkedValue _ .erased`.
   - `Installed`: `NoCheckedByteArrayStep` + `LinkerStringRead.byteArrayRead_installs`.
   - `Operates`: `LinkerStringRead.byteArrayUget_trusted_operation` + `JointHelpers.retarget`.
3. **Combined entry**:
   - `all := (ArrayRead.withFixed.union stringCmpEntry ...).union byteArrayUgetEntry ...`
     (`Fixed` + `Array.{size,usize,ugetBorrowed,uget}` + `String.{compare,decEq,decidableLT}`
     + `ByteArray.uget`).

## Scope note on `.tagged`-size reads (`ByteArray.size`, `String.utf8ByteSize`, `String.length`)

Unlike `Array.size` (where 4- or 8-byte elements bound `xs.size < 2^30 ≤ maxTaggedPayload`
under 32-bit `MemoryState`), 1-byte-per-element `ByteArray` and `String` objects of length
`2^31 ≤ len < 2^32` fit in a 32-bit `MemoryState` (`32 + 2^31 < 2^32`). For such objects,
`leafTable` returns `.leaf (.natural len)` rather than `.tagged`:
- Declaring return type `.tagged` fails `Served.total` on unrestricted `MemRel true`
  (adding a length condition to `covers` is forbidden by `JointTable`).
- Declaring return type `.tobject` requires an allocating `HelperStore.allocating` proof over
  `tableHostIn` for `String.utf8ByteSize` and `String.length` (handled in `JointStringSize.lean`),
  whereas `ResidentByteArray.sizeFunctionFor` traps unmarked (`.unreachable`) on `len ≥ 0x80000000`.
These three size helpers are therefore intentionally excluded from this non-allocating
`tableHost` entry rather than weakening `covers`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.StringRead

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerStringRead FirTalos.Binary.StringReadContract
open FirTalos.Binary.StringReadContractAll FirTalos.Binary.HelperExports
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok linkModule_runs
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyStepsPlanned applyPersistentPlan isTailCallStep
  requiresMaterializedBodies helperTailCalls rewriteFunctionBatch RewritePlan sourceTailCalls
  transform from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private calls_of_declCalls declCalls from FirTalos.Binary.LinkerStringRead
open private implementationHelperNames from Fir.Wasm.Emit.ResidentString
open private internalizeRuntime internalizeRuntimeOne from Fir.Wasm.Emit.ResidentFloat
open private installPanic validateOutput_preservesImports from Fir.Wasm.Emit.ResidentPanicReport
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
open private installCacheAwareRewind from Fir.Wasm.Emit.ResidentCache
open private internalizeBindings Binding from Fir.Wasm.Emit.ResidentMutation
open private routeOne from Fir.Wasm.Emit.CachedExport
open private RuntimeBinding validateInput validateOutput internalizeOperation
  internalizeOperationUnchecked internalizeOperationsUnchecked
  internalizeOperationWithCallSiteRewrites from Fir.Wasm.Emit.ResidentRuntime

private theorem mapError_ok {α β γ : Type} {f : α → β} {x : Except α γ} {y : γ}
    (h : x.mapError f = .ok y) : x = .ok y := by
  cases x <;> cases h; rfl

private theorem transform_ok {ε : Type} [Repr ε] {label : String}
    {link : FwModule → Except ε FwModule} {m out : FwModule}
    (h : transform label link m = .ok out) : link m = .ok out :=
  mapError_ok h

/-! ## Section 1: Shared import-metadata and target-agreement bridges -/

/-- Any accepted compiled external declaration returning `.scalar .uint8` with
`Spec.isPanicCore n attr = false` yields `OrdinaryExternalImport hosted l n`. -/
theorem ordinaryExternalImport_of_uint8 {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact} {before : FwModule}
    {n : Name} {d : Spec.Decl} {attr : ExternAttrData} {l : Nat}
    (prog : ProgramFacts mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (warm : WarmImports art hosted before)
    (found : mod.program.findDecl? n = some d)
    (ext : d.value = .extern attr)
    (notPanic : Spec.isPanicCore n attr = false)
    (hRet : ImpureType.ofExpr? d.type = some (.scalar .uint8)) :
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
        have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type (.scalar .uint8) hRet
        have hArr : Fir.Wasm.resultKinds d.type = .ok #[.uint8] := by
          unfold Fir.Wasm.resultKinds
          rw [hAbi]; rfl
        have hEqR : s.signature.results = #[.uint8] := (Except.ok.inj (hArr.symm.trans hResKinds)).symm
        simp [hEqR]
      refine ⟨hResSz, fun ts hTs => ?_⟩
      cases Option.some.inj (hTs.symm.trans hMetaEq)
      simp only [meta_, dName]
      exact notPanic
  exact ⟨fun s hAt hKey => (hImp s hAt hKey).1, fun s ts hAt hKey hTs => (hImp s hAt hKey).2 ts hTs⟩

/-- For any non-array-read private name, `typedTarget mod tables (tableHost mod)` agrees with
`liveTarget mod tables (scalarExternalTarget mod)`. -/
theorem scalarTarget_agrees_live {mod : Spec.Module} {tables : ClosureTables} {n : Name}
    (hNotArr : isArrayRead n = false) (io : (mod.metaOf n).publicIO = false) :
    AgreesAt (liveTarget mod tables (scalarExternalTarget mod))
      (typedTarget mod tables (tableHost mod)) n := by
  intro args s w
  by_cases h : TypedCall mod tables n args s
  · left
    obtain ⟨q, hH, am, hEq, wf, _, live, mem, vals⟩ := id h
    have hL : LiveCall mod tables n args s := ⟨q, hH, am, hEq, wf, live, mem, vals⟩
    simp only [typedTarget, liveTarget, h, hL, ↓reduceIte, tableHost, hNotArr, Bool.false_eq_true,
      scalarExternalTarget, withPublicHost, io]
  · right
    exact ⟨"no related typed arguments", by simp only [typedTarget, h, ↓reduceIte]⟩

/-- For any non-array-read private name, `typedTarget mod tables (tableHost mod)` agrees with
`canonicalLiveTarget mod tables (scalarExternalTarget mod)`. -/
theorem scalarTarget_agrees_canonicalLive {mod : Spec.Module} {tables : ClosureTables} {n : Name}
    (hNotArr : isArrayRead n = false) (io : (mod.metaOf n).publicIO = false) :
    AgreesAt (canonicalLiveTarget mod tables (scalarExternalTarget mod))
      (typedTarget mod tables (tableHost mod)) n := by
  intro args s w
  by_cases h : TypedCall mod tables n args s
  · left
    obtain ⟨q, hH, am, hEq, wf, _, live, mem, vals⟩ := id h
    have hC : CanonicalLiveCall mod tables n args s :=
      ⟨q, hH, am, hEq, wf, live, mem, mem.2.headers, vals⟩
    simp only [typedTarget, canonicalLiveTarget, h, hC, ↓reduceIte, tableHost, hNotArr,
      Bool.false_eq_true, scalarExternalTarget, withPublicHost, io]
  · right
    exact ⟨"no related typed arguments", by simp only [typedTarget, h, ↓reduceIte]⟩

private theorem host_eq_scalar {m : Spec.Module} {n : Name} (hNotArr : isArrayRead n = false)
    (io : (m.metaOf n).publicIO = false)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    tableHost m n args s w = scalarExternalTarget m n args s w := by
  simp only [tableHost, hNotArr, Bool.false_eq_true, ↓reduceIte, scalarExternalTarget,
    withPublicHost, io]

private theorem meaning_eq_scalar {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hNotArr : isArrayRead q.name = false) :
    tablePrimitives.meaning q h w = scalarPrimitives.meaning q h w := by
  simp only [tablePrimitives, Contract.Primitives.select, hNotArr, Bool.false_eq_true, ↓reduceIte]

private theorem scalarPrimitives_world_indep {q : Spec.Request .bits32}
    {h h1 h2 : Spec.Heap .bits32} {v1 v2 : Spec.Value .bits32} {w1 w2 : Nat}
    (h1' : scalarPrimitives.meaning q h w1 = .ok v1 h1 w1 none)
    (h2' : scalarPrimitives.meaning q h w2 = .ok v2 h2 w2 none) : v1 = v2 := by
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w1 = _ at h1'
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w2 = _ at h2'
  unfold leafMeaning at h1' h2'
  cases hCond : (allLent q.params q.args && q.resultMode == .owned)
  · simp [hCond] at h1'
  · simp only [hCond, ↓reduceIte] at h1' h2'
    cases hBind : (contents h q.args).bind fun args => do (← leafTable q.name) args with
    | none => rw [hBind] at h1'; cases h1'
    | some c =>
      rw [hBind] at h1' h2'
      cases hOk : (answerable c && (build h c).2.matchesType q.result)
      · simp [hOk] at h1'
      · simp only [hOk, ↓reduceIte, Spec.Reply.ok.injEq] at h1' h2'
        exact h1'.1.symm.trans h2'.1

/-! ## Section 2: `String.{compare, decEq, decidableLT}` definitions, `Served`, and `Installed` -/

/-- The three zero-position `UInt8`-returning `String` comparison externals. -/
def StringCmpDecl (n : Name) : Prop :=
  n = ``String.compare ∨ n = ``String.decEq ∨ n = ``String.decidableLT

/-- The resident helper emitted for each `StringCmpDecl`. -/
def stringCmpHelper (n : Name) : FwFunction :=
  if n == ``String.compare then ResidentString.stringCompareFunction
  else if n == ``String.decEq then ResidentString.stringDecEqFunction
  else ResidentString.stringDecidableLTFunction

/-- Signature-only typing predicate for `String.{compare, decEq, decidableLT}`
(zero conditions on call arguments). -/
def StringCmpTyped (m : Spec.Module) (n : Name) : Prop :=
  StringCmpDecl n ∧
  ∃ d attr p0 p1,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1] ∧ p0.borrow = true ∧ p1.borrow = true ∧
    ImpureType.ofExpr? d.type = some (.scalar .uint8)

private theorem stringCmp_not_arrayRead {n : Name} (h : StringCmpDecl n) :
    isArrayRead n = false := by
  rcases h with rfl | rfl | rfl <;> rfl

private theorem stringCmp_not_flat {n : Name} (h : StringCmpDecl n) :
    ¬ FirTalos.Binary.ExternalNames.Flat n := by
  rintro ⟨s, hs⟩
  rcases h with rfl | rfl | rfl <;> cases hs

private theorem stringCmp_helper_name {n : Name} (h : StringCmpDecl n) :
    (stringCmpHelper n).name = ResidentString.externalName n := by
  rcases h with rfl | rfl | rfl <;> rfl

private theorem stringCmp_helper_invariants {n : Name} (h : StringCmpDecl n) :
    ReadHelperInvariants (stringCmpHelper n) := by
  rcases h with rfl | rfl | rfl
  · exact stringCompare_invariants
  · exact stringDecEq_invariants
  · exact stringDecidableLT_invariants

private theorem stringCmp_to_stringRead {n : Name} (h : StringCmpDecl n) :
    StringReadDecl n := by
  rcases h with rfl | rfl | rfl <;> simp [StringReadDecl]

theorem stringCmp_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : StringCmpTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ (b : UInt8), ∀ w,
      tablePrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none ∧
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none := by
  obtain ⟨hDecl, d, attr, p0, p1, found, ext, quiet, ps, hB0, hB1, hRet⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, _, _⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have hPriv : q.publicIO = false := by
    rw [← io]; exact prog.priv q.name d found attr ext quiet
  have hMode : q.resultMode = .owned := by
    have hM := (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found
    rw [← mode, hM]
    rcases hDecl with h | h | h <;> (rw [h]; rfl)
  have hRes : q.result = .scalar .uint8 := Option.some.inj (result.symm.trans hRet)
  have hNameOr : q.name = ``String.decEq ∨ q.name = ``String.decidableLT ∨ q.name = ``String.compare := by
    rcases hDecl with h | h | h
    · exact .inr (.inr h)
    · exact .inl h
    · exact .inr (.inl h)
  obtain ⟨b, hOk0⟩ := stringPair_typed_meaning (w := 0) hNameOr hPriv hMode hRes
    ⟨p0, p1, params.trans ps, hB0, hB1⟩ typed live
  refine ⟨b, fun w => ?_⟩
  have hS : scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none := by
    obtain ⟨b', hOkW⟩ := stringPair_typed_meaning (w := w) hNameOr hPriv hMode hRes
      ⟨p0, p1, params.trans ps, hB0, hB1⟩ typed live
    have hV := scalarPrimitives_world_indep hOk0 hOkW
    injection hV with hSc
    injection hSc with hEq
    subst hEq; exact hOkW
  exact ⟨by rw [meaning_eq_scalar (stringCmp_not_arrayRead hDecl)]; exact hS, hS⟩

theorem stringCmp_served : Served tablePrimitives tableHost StringCmpTyped where
  total w prog t wf typed live _ :=
    let ⟨_, eq⟩ := stringCmp_answers prog t wf typed live
    ⟨_, _, (eq w).1⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live mem vals ok := by
    obtain ⟨b, eq⟩ := stringCmp_answers prog t wf typed live
    rw [(eq w).1] at ok
    cases ok
    refine .inr ⟨lane (.uint8 b), s, am, ?_, Nat.le_refl _, .refl _, mem, lane_rel (.uint8 b),
      Nat.le_refl _, Nat.le_add_right _ _⟩
    have hIo : (m.metaOf q.name).publicIO = false := by
      obtain ⟨_, d, attr, _, _, found, ext, quiet, _⟩ := t
      exact prog.priv q.name d found attr ext quiet
    rw [host_eq_scalar (stringCmp_not_arrayRead t.1) hIo]
    exact scalar_target hIo wf live mem.heap vals (eq w).2

/-- The `Rooted` helper property for `stringCmpHelper n` directly from `Has out.functions (stringReadHelpers n)`. -/
private theorem stringCmpHelper_rooted_of_has {out : FwModule} {n : Name}
    (hDecl : StringCmpDecl n) (hHas : Has out.functions (stringReadHelpers n)) :
    Rooted out.functions (stringCmpHelper n) := by
  have hMem : ∀ d ∈ stringReadHelpers n, ∃ g ∈ out.functions, g.name = d.name := fun d hd =>
    let ⟨g, hG, hSame⟩ := hHas d hd; ⟨g, hG, hSame.name⟩
  have hInv := stringCmp_helper_invariants hDecl
  have hHere : Has out.functions [stringCmpHelper n] := by
    intro f hf
    cases List.mem_singleton.mp hf
    apply hHas
    rcases hDecl with rfl | rfl | rfl <;> simp [stringCmpHelper, stringReadHelpers]
  refine ⟨hHere _ (by simp), hInv.settled, ?_, hInv.helper, hInv.real⟩
  rcases hDecl with rfl | rfl | rfl
  · change Calls _ ResidentString.stringCompareFunction.body
    refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
    have hL : declCalls ResidentString.stringCompareFunction.body =
        [ResidentString.validateName, ResidentString.validateName,
         ResidentString.byteLengthName, ResidentString.byteLengthName] := rfl
    rw [hL] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hMem ResidentString.validateFunction (by simp [stringReadHelpers])
    · exact hMem ResidentString.validateFunction (by simp [stringReadHelpers])
    · exact hMem ResidentString.byteLengthFunction (by simp [stringReadHelpers])
    · exact hMem ResidentString.byteLengthFunction (by simp [stringReadHelpers])
  · change Calls _ ResidentString.stringDecEqFunction.body
    refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
    have hL : declCalls ResidentString.stringDecEqFunction.body =
        [ResidentString.externalName ``String.compare] := rfl
    rw [hL] at h; cases List.mem_singleton.mp h
    exact hMem ResidentString.stringCompareFunction (by simp [stringReadHelpers])
  · change Calls _ ResidentString.stringDecidableLTFunction.body
    refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
    have hL : declCalls ResidentString.stringDecidableLTFunction.body =
        [ResidentString.externalName ``String.compare] := rfl
    rw [hL] at h; cases List.mem_singleton.mp h
    exact hMem ResidentString.stringCompareFunction (by simp [stringReadHelpers])

/-- Complete `HelperInstalled` for `String.{compare, decEq, decidableLT}` across all
non-cache, non-tail steps. -/
def stringCmpInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ StringCmpDecl n)
      (fun _ t p fs => ∃ n, t = .declaration n ∧ StringCmpDecl n ∧
        p = [.call (.declaration (stringCmpHelper n).name)] ∧ fs = [stringCmpHelper n]) :=
  .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (fun _ _ _ => ⟨trivial, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hDecl⟩ s nc light ss m out _ run
      have hSD := stringCmp_to_stringRead hDecl
      have mkSame : Slots n n m.functions out.functions →
          StepAt (fun p fs => ∃ k, CallTarget.declaration n = CallTarget.declaration k ∧
            StringCmpDecl k ∧ p = [.call (.declaration (stringCmpHelper k).name)] ∧
            fs = [stringCmpHelper k]) (.declaration n) m out := fun rows => by
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      have mkInst : Has out.functions (stringReadHelpers n) →
          Slots n (ResidentString.externalName n) m.functions out.functions →
          StepAt (fun p fs => ∃ k, CallTarget.declaration n = CallTarget.declaration k ∧
            StringCmpDecl k ∧ p = [.call (.declaration (stringCmpHelper k).name)] ∧
            fs = [stringCmpHelper k]) (.declaration n) m out := fun hHas rows => by
        rw [← stringCmp_helper_name hDecl] at rows
        refine ⟨_, .inr ⟨[stringCmpHelper n], ⟨n, rfl, hDecl, rfl, rfl⟩,
          by simpa using stringCmpHelper_rooted_of_has hDecl hHas,
          by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      by_cases hS1 : s = .stringOperations
      · rcases stringRead_step_installs (.inl hS1) hSD run with hId | ⟨hHas, hSl⟩
        · exact mkSame hId
        · exact mkInst hHas hSl
      · by_cases hS2 : s = .stringOperationsAvailable
        · rcases stringRead_step_installs (.inr hS2) hSD run with hId | ⟨hHas, hSl⟩
          · exact mkSame hId
          · exact mkInst hHas hSl
        · exact mkSame (stringRead_other_step_slots_id nc light hS1 hS2 hSD run))
    (by
      rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl⟩ _ there
      exact there _ rfl)

/-! ## Section 3: Pre-string import preservation & `compiled_stringCmp_kept_deps` -/

/-- `m` contains an external import for declaration `n`. -/
def HasExtImport (n : Name) (m : FwModule) : Prop :=
  ∃ imp ∈ m.imports, imp.key = .external n

private theorem hasExtImport_of_runtime_filter {n : Name} {m : FwModule}
    (h : HasExtImport n m) (ops : Array RuntimeOp) :
    ∃ imp ∈ ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (fun i => i.operation?.isNone),
      imp.key = .external n := by
  obtain ⟨imp, hMem, hKey⟩ := h
  refine ⟨imp, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, ?_⟩), hKey⟩
  simp [Fir.Wasm.Import.operation?, hKey]

private theorem hasExtImport_of_decl_filter {n : Name} {m : FwModule}
    (h : HasExtImport n m) {p : Fir.Wasm.Import → Bool}
    (hp : ∀ imp, imp.key = .external n → p imp = true) :
    ∃ imp ∈ m.imports.filter p, imp.key = .external n := by
  obtain ⟨imp, hMem, hKey⟩ := h
  exact ⟨imp, Array.mem_filter.mpr ⟨hMem, hp imp hKey⟩, hKey⟩

private theorem hasExtImport_of_contains_filter {n : Name} {m : FwModule}
    (h : HasExtImport n m) {ds : Array Name} (hNot : ds.contains n = false) :
    ∃ imp ∈ m.imports.filter (fun import_ =>
        match import_.declaration? with
        | some declaration => !ds.contains declaration
        | none => true),
      imp.key = .external n :=
  hasExtImport_of_decl_filter h fun imp hKey => by
    simp only [Fir.Wasm.Import.declaration?, hKey, hNot, Bool.not_false]

private theorem not_contains_of_filter_subset {n : Name} {base : Array Name}
    {pred : Name → Bool} (hNot : base.contains n = false) :
    (base.filter pred).contains n = false := by
  cases hC : (base.filter pred).contains n with
  | false => rfl
  | true =>
    have hMem := (Array.mem_filter.mp (Array.mem_of_contains_eq_true hC)).1
    have hIn : base.contains n = true :=
      Array.contains_iff_exists_mem_beq.mpr ⟨n, hMem, beq_self_eq_true n⟩
    rw [hIn] at hNot; cases hNot

private theorem runtimeUnchecked_keeps_import {n : Name} {op : RuntimeOp} {nm : Name}
    {f : FwFunction} {m out : FwModule} (h : HasExtImport n m)
    (ok : internalizeOperationUnchecked op nm f m = .ok out) : HasExtImport n out := by
  have hP : Post (HasExtImport n) (internalizeOperationUnchecked op nm f m) := by
    unfold internalizeOperationUnchecked
    cases m.memory <;> dsimp only
    all_goals
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.keep fun _ _ => ?_ | split
      all_goals exact hasExtImport_of_runtime_filter h _
  exact hP out ok

private theorem runtimeOpsUnchecked_keeps_import {n : Name} {bs : Array RuntimeBinding}
    {m out : FwModule} (h : HasExtImport n m)
    (ok : internalizeOperationsUnchecked bs m = .ok out) : HasExtImport n out := by
  have hP : Post (HasExtImport n) (internalizeOperationsUnchecked bs m) := by
    unfold internalizeOperationsUnchecked
    cases m.memory <;> dsimp only
    all_goals
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.keep fun _ _ => ?_
      all_goals first | exact h | exact hasExtImport_of_runtime_filter h _
  exact hP out ok

private theorem runtimeOp_keeps_import {n : Name} {op : RuntimeOp} {nm : Name}
    {f : FwFunction} {m out : FwModule} (h : HasExtImport n m)
    (ok : internalizeOperation op nm f m false = .ok out) : HasExtImport n out := by
  unfold internalizeOperation validateInput validateOutput at ok
  simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok
  cases hU : internalizeOperationUnchecked op nm f m with
  | error _ => rw [hU] at ok; cases ok
  | ok mid =>
    rw [hU] at ok; cases ok
    exact runtimeUnchecked_keeps_import h hU

private theorem runtimeOpWithRewrites_keeps_import {n : Name}
    {rws : Array ResidentCallSite.Rewrite} {op : RuntimeOp} {nm : Name}
    {f : FwFunction} {m out : FwModule} (h : HasExtImport n m)
    (ok : internalizeOperationWithCallSiteRewrites rws op nm f m false = .ok out) :
    HasExtImport n out := by
  unfold internalizeOperationWithCallSiteRewrites validateInput validateOutput at ok
  simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok
  cases hR : (ResidentCallSite.rewriteModuleFunctions rws m).mapError ResidentRuntime.LinkError.callSite with
  | error _ => rw [hR] at ok; cases ok
  | ok fns =>
    rw [hR] at ok
    dsimp only at ok
    cases hU : internalizeOperationUnchecked op nm f
        { m with functions := fns, runtimeOperations := Fir.Wasm.collectRuntimeOps fns } with
    | error _ => rw [hU] at ok; cases ok
    | ok mid =>
      rw [hU] at ok; cases ok
      let m1 : FwModule := {
        m with
        functions := fns
        runtimeOperations := Fir.Wasm.collectRuntimeOps fns }
      exact runtimeUnchecked_keeps_import (m := m1) h hU

private theorem internalizeBindings_keeps_import {n : Name} {bs : Array Binding}
    {m out : FwModule} (h : HasExtImport n m)
    (ok : internalizeBindings bs m = .ok out) : HasExtImport n out := by
  have hP : Post (HasExtImport n) (internalizeBindings bs m) := by
    unfold internalizeBindings
    post
    exact hasExtImport_of_runtime_filter h _
  exact hP out ok

private theorem installCacheAwareRewind_keeps_import {n : Name} {idx : Nat}
    {m out : FwModule} (h : HasExtImport n m)
    (ok : installCacheAwareRewind m idx = .ok out) : HasExtImport n out := by
  have hP : Post (HasExtImport n) (installCacheAwareRewind m idx) := by
    unfold installCacheAwareRewind
    post
    exact h
  exact hP out ok

private theorem Post.runtimeOpsUnchecked_of {n : Name} {bs : Array RuntimeBinding}
    {m0 m1 : FwModule} {f : FwModule → Except ResidentRuntime.LinkError FwModule}
    (h : HasExtImport n m0) (hEq : m1.imports = m0.imports)
    (next : ∀ m2, HasExtImport n m2 → Post (HasExtImport n) (f m2)) :
    Post (HasExtImport n) (internalizeOperationsUnchecked bs m1 >>= f) :=
  Post.bind (HasExtImport n)
    (fun _ ok => runtimeOpsUnchecked_keeps_import
      (let ⟨imp, hMem, hKey⟩ := h; ⟨imp, hEq.symm ▸ hMem, hKey⟩) ok) next

private theorem Post.mutBindings {n : Name} {bs : Array Binding} {m : FwModule}
    {f : FwModule → Except ResidentMutation.LinkError FwModule}
    (h : HasExtImport n m)
    (next : ∀ m1, HasExtImport n m1 → Post (HasExtImport n) (f m1)) :
    Post (HasExtImport n) (internalizeBindings bs m >>= f) :=
  Post.bind (HasExtImport n) (fun _ ok => internalizeBindings_keeps_import h ok) next

private theorem Post.cacheRewind_of {n : Name} {idx : Nat} {m0 m1 : FwModule}
    {ops : Array RuntimeOp} {f : FwModule → Except ResidentCache.LinkError FwModule}
    (h : HasExtImport n m0)
    (hEq : m1.imports = ops.mapIdx Fir.Wasm.runtimeImport ++ m0.imports.filter (·.operation?.isNone))
    (next : ∀ m2, HasExtImport n m2 → Post (HasExtImport n) (f m2)) :
    Post (HasExtImport n) (installCacheAwareRewind m1 idx >>= f) :=
  Post.bind (HasExtImport n)
    (fun _ ok => installCacheAwareRewind_keeps_import (by
      obtain ⟨imp, hMem, hKey⟩ := hasExtImport_of_runtime_filter h ops
      exact ⟨imp, hEq.symm ▸ hMem, hKey⟩) ok) next

private theorem scalarBox_keeps_import {n : Name} (hNe : n ≠ `UInt32.decEq)
    {ops : Array RuntimeOp} {m out : FwModule} (h : HasExtImport n m)
    (ok : ResidentScalarBox.internalizeOperations m ops false = .ok out) :
    HasExtImport n out := by
  have hP : Post (HasExtImport n) (ResidentScalarBox.internalizeOperations m ops false) := by
    unfold ResidentScalarBox.internalizeOperations
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      obtain ⟨imp, hMem, hKey⟩ := h
      refine ⟨imp, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, ?_⟩), hKey⟩
      simp [Fir.Wasm.Import.operation?, Fir.Wasm.Import.declaration?, hKey, hNe]
  exact hP out ok

/-- Names left untouched by the two common steps that can remove a declaration. -/
def OutsideCommon (n : Name) : Prop :=
  n ≠ ResidentRuntime.getObjTagNatDeclaration ∧ n ≠ `UInt32.decEq

open private installClosureApplicationGlobals from Fir.Wasm.Emit.ResidentRuntime in
theorem common_keeps_import {n : Name} (outside : OutsideCommon n)
    {s : ResidentLinker.Step} (hMem : s ∈ ResidentLinker.commonSteps.toList)
    {m out : FwModule} (h : HasExtImport n m) (ok : applyStep false s m = .ok out) :
    HasExtImport n out := by
  obtain ⟨hNeTag, hNeU32⟩ := outside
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
    have hP : Post (HasExtImport n) (ResidentRuntime.internalizeGetObjTagNat m false) := by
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
    have hP : Post (HasExtImport n) (ResidentRuntime.internalizeReadProjections m false) := by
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
    have hP : Post (HasExtImport n) (ResidentAllocator.install m false) := by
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
    have hP : Post (HasExtImport n) (ResidentRuntime.internalizeClosureProjections m false) := by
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
    have hP : Post (HasExtImport n) (ResidentRuntime.internalizeClosureMatches m false) := by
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
    have hP : Post (HasExtImport n) (ResidentConstructor.internalizeConstructors m false) := by
      unfold ResidentConstructor.internalizeConstructors
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- immediateNaturals
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentLiteral.internalizeImmediateNaturals m false) := by
      unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- partialApplications
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentClosureAllocation.internalizePartialApplications m false) := by
      unfold ResidentClosureAllocation.internalizePartialApplications
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- setters
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentMutation.internalizeSetters m false) := by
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
    have hP : Post (HasExtImport n) (ResidentReferenceCount.internalizeIncrements m false) := by
      unfold ResidentReferenceCount.internalizeIncrements
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · -- releases
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hSpec : HasExtImport n (ResidentRelease.specializeCheckedDecrements m) :=
      hasExtImport_of_runtime_filter h _
    have hP : Post (HasExtImport n) (ResidentRelease.internalizeReleases m false) := by
      unfold ResidentRelease.internalizeReleases
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_runtime_filter hSpec _
    exact hP out ok'
  · -- tagSetters
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentMutation.internalizeTagSetters m false) := by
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
    have hP : Post (HasExtImport n) (ResidentCache.internalizeCacheSets m false) := by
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

private theorem string_outside_common {n : Name} (hDecl : StringReadDecl n) :
    OutsideCommon n := by
  rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold OutsideCommon <;> decide

theorem preStringCommon_keeps_import {n : Name} (hDecl : StringReadDecl n)
    {s : ResidentLinker.Step} (hMem : s ∈ ResidentLinker.commonSteps.toList)
    {m out : FwModule} (h : HasExtImport n m) (ok : applyStep false s m = .ok out) :
    HasExtImport n out := by
  exact common_keeps_import (string_outside_common hDecl) hMem h ok

/-- The 11 family steps in `closedApplicationFamilySteps` strictly before `.stringOperationsAvailable`. -/
def PreStringFamilyStep (s : ResidentLinker.Step) : Prop :=
  s = .numericAvailable ∨ s = .bigNumeric ∨ s = .natArithmeticAvailable ∨
  s = .fixedWidthAvailable ∨ s = .floatAvailable ∨ s = .arraysTrustedAvailable ∨
  s = .byteArraysTrustedAvailable ∨ s = .natModAvailable ∨ s = .natShiftAvailable ∨
  s = .platformAvailable ∨ s = .usizeAvailable

private theorem floatRuntimeOne_keeps_import {n : Name} {m out : FwModule} {op : RuntimeOp}
    (h : HasExtImport n m) (ok : internalizeRuntimeOne m op = .ok out) : HasExtImport n out := by
  have hP : Post (HasExtImport n) (internalizeRuntimeOne m op) := by
    unfold internalizeRuntimeOne
    post
    exact hasExtImport_of_runtime_filter h _
  exact hP out ok

private theorem floatRuntime_keeps_import {n : Name} {m out : FwModule}
    (h : HasExtImport n m) (ok : internalizeRuntime m = .ok out) : HasExtImport n out := by
  unfold internalizeRuntime at ok
  rw [← Array.foldlM_toList] at ok
  have hL : ∀ (xs : List RuntimeOp) (a b : FwModule),
      HasExtImport n a → xs.foldlM internalizeRuntimeOne a = .ok b → HasExtImport n b := by
    intro xs
    induction xs with
    | nil => intro a b hA hOk; cases hOk; exact hA
    | cons x tl ih =>
      intro a b hA hOk
      simp only [List.foldlM_cons] at hOk
      obtain ⟨mid, h1, h2⟩ := bind_ok hOk
      exact ih mid b (floatRuntimeOne_keeps_import hA h1) h2
  exact hL _ m out h ok

private theorem Post.floatRt {n : Name} {m : FwModule}
    {f : FwModule → Except ResidentFloat.LinkError FwModule}
    (h : HasExtImport n m)
    (next : ∀ m1, HasExtImport n m1 → Post (HasExtImport n) (f m1)) :
    Post (HasExtImport n) (internalizeRuntime m >>= f) :=
  Post.bind (HasExtImport n) (fun _ ok => floatRuntime_keeps_import h ok) next

open private internalizeSelected from Fir.Wasm.Emit.ResidentFixedWidth in
private theorem fixedWidthAvailable_keeps_import {n : Name} (hNot : ResidentFixedWidth.externalDeclarations.contains n = false)
    {m out : FwModule} (h : HasExtImport n m)
    (ok : ResidentFixedWidth.internalizeAvailable m false = .ok out) : HasExtImport n out := by
  have hP : Post (HasExtImport n) (ResidentFixedWidth.internalizeAvailable m false) := by
    unfold ResidentFixedWidth.internalizeAvailable internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals first | exact h | exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
  exact hP out ok

open private internalizeSelected from Fir.Wasm.Emit.ResidentArray in
private theorem arraysTrustedAvailable_keeps_import {n : Name}
    (hNot : ResidentArray.availableExternalDeclarations.contains n = false)
    {m out : FwModule} (h : HasExtImport n m)
    (ok : ResidentArray.internalizeAvailableTrusted m false = .ok out) : HasExtImport n out := by
  have hP : Post (HasExtImport n) (ResidentArray.internalizeAvailableTrusted m false) := by
    unfold ResidentArray.internalizeAvailableTrusted internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
  exact hP out ok

open private internalizeSelected trustedCalls from Fir.Wasm.Emit.ResidentByteArray in
private theorem byteArraysTrustedAvailable_keeps_import {n : Name}
    (hNeU32 : n ≠ `UInt32.decEq) (hNot : ResidentByteArray.externalDeclarations.contains n = false)
    {m out : FwModule} (h : HasExtImport n m)
    (ok : ResidentByteArray.internalizeAvailableTrusted m false = .ok out) : HasExtImport n out := by
  unfold ResidentByteArray.internalizeAvailableTrusted at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h
  · have hMid : ∃ mid, HasExtImport n mid ∧
        internalizeSelected mid
          (ResidentByteArray.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d))
          trustedCalls false = .ok out := by
      split at ok
      · obtain ⟨mid, hPure, hSel⟩ := bind_ok ok
        cases hPure; exact ⟨m, h, hSel⟩
      · obtain ⟨mid, hBox, hSel⟩ := bind_ok ok
        exact ⟨mid, scalarBox_keeps_import hNeU32 h (mapError_ok hBox), hSel⟩
    obtain ⟨mid, hM, hSel⟩ := hMid
    have hP : Post (HasExtImport n) (internalizeSelected mid
        (ResidentByteArray.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d))
        trustedCalls false) := by
      unfold internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals exact hasExtImport_of_contains_filter hM (not_contains_of_filter_subset hNot)
    exact hP out hSel

/-- The arithmetic steps before the first container family. -/
def PreArrayFamilyStep (s : ResidentLinker.Step) : Prop :=
  s = .numericAvailable ∨ s = .bigNumeric ∨ s = .natArithmeticAvailable ∨
    s = .fixedWidthAvailable ∨ s = .floatAvailable

def OutsideNumeric (n : Name) : Prop :=
  ResidentNumeric.externalDeclarations.contains n = false ∧
  ResidentNatArithmetic.externalDeclarations.contains n = false ∧
  ResidentFixedWidth.externalDeclarations.contains n = false ∧
  ResidentFloat.externalDeclarations.contains n = false

theorem preArrayFamily_keeps_import {n : Name} (outside : OutsideNumeric n)
    {s : ResidentLinker.Step} (hPre : PreArrayFamilyStep s)
    {m out : FwModule} (h : HasExtImport n m) (ok : applyStep false s m = .ok out) :
    HasExtImport n out := by
  obtain ⟨num, nat, fixed, float⟩ := outside
  rcases hPre with rfl | rfl | rfl | rfl | rfl
  · -- numericAvailable
    have hNot := num
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentNumeric.internalizeAvailable m false) := by
      unfold ResidentNumeric.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
    exact hP out ok'
  · -- bigNumeric
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentBigNumeric.internalize m false) := by
      unfold ResidentBigNumeric.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      obtain ⟨imp, hMem, hKey⟩ := h
      exact ⟨imp, hMem, hKey⟩
    exact hP out ok'
  · -- natArithmeticAvailable
    have hNot := nat
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentNatArithmetic.internalizeAvailable m false) := by
      unfold ResidentNatArithmetic.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | (obtain ⟨imp, hMem, hKey⟩ := h; exact ⟨imp, hMem, hKey⟩)
        | exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
    exact hP out ok'
  · -- fixedWidthAvailable
    have hNot := fixed
    unfold applyStep at ok; dsimp only at ok
    exact fixedWidthAvailable_keeps_import hNot h (transform_ok ok)
  · -- floatAvailable
    have hNot := float
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.floatRt h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      all_goals first | exact h | exact hasExtImport_of_contains_filter h1 (not_contains_of_filter_subset hNot)
    exact hP out ok'

/-- Conditions shared by all clients of the resident string step. -/
def OutsidePreString (n : Name) : Prop :=
  OutsideCommon n ∧ OutsideNumeric n ∧
  ResidentArray.availableExternalDeclarations.contains n = false ∧
  ResidentByteArray.externalDeclarations.contains n = false ∧
  n ≠ ResidentNatMod.declaration ∧ n ≠ ResidentNatShift.declaration ∧
  n ≠ ResidentNatShift.log2Declaration ∧ n ≠ ResidentPlatform.declaration ∧
  ResidentUSize.externalDeclarations.contains n = false

theorem stringRead_outside {n : Name} (hDecl : StringReadDecl n) : OutsidePreString n := by
  rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold OutsidePreString OutsideCommon OutsideNumeric <;> decide +kernel

theorem preStringFamily_keeps_import {n : Name} (outside : OutsidePreString n)
    {s : ResidentLinker.Step} (hPre : PreStringFamilyStep s)
    {m out : FwModule} (h : HasExtImport n m) (ok : applyStep false s m = .ok out) :
    HasExtImport n out := by
  obtain ⟨⟨_, hNeU32⟩, num, arr, bytes, hNeMod, hNeSr, hNeLog, hNePlat, usize⟩ := outside
  have split : PreArrayFamilyStep s ∨ s = .arraysTrustedAvailable ∨
      s = .byteArraysTrustedAvailable ∨ s = .natModAvailable ∨ s = .natShiftAvailable ∨
      s = .platformAvailable ∨ s = .usizeAvailable := by
    simpa only [PreArrayFamilyStep, PreStringFamilyStep, or_assoc] using hPre
  rcases split with earlier | rfl | rfl | rfl | rfl | rfl | rfl
  · exact preArrayFamily_keeps_import num earlier h ok
  · -- arraysTrustedAvailable
    have hNot := arr
    unfold applyStep at ok; dsimp only at ok
    exact arraysTrustedAvailable_keeps_import hNot h (transform_ok ok)
  · -- byteArraysTrustedAvailable
    have hNot := bytes
    unfold applyStep at ok; dsimp only at ok
    exact byteArraysTrustedAvailable_keeps_import hNeU32 hNot h (transform_ok ok)
  · -- natModAvailable
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentNatMod.internalizeAvailable m false) := by
      unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (exact hasExtImport_of_decl_filter h fun imp hKey => by
            simp [Fir.Wasm.Import.declaration?, hKey, hNeMod])
    exact hP out ok'
  · -- natShiftAvailable
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentNatShift.internalizeAvailable m false) := by
      unfold ResidentNatShift.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (exact hasExtImport_of_decl_filter h fun imp hKey => by
            simp [Fir.Wasm.Import.declaration?, hKey, hNeSr, hNeLog])
    exact hP out ok'
  · -- platformAvailable
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentPlatform.internalizeAvailable m false) := by
      unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (exact hasExtImport_of_decl_filter h fun imp hKey => by
            simp [Fir.Wasm.Import.declaration?, hKey, hNePlat])
    exact hP out ok'
  · -- usizeAvailable
    have hNot := usize
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport n) (ResidentUSize.internalizeAvailable m false) := by
      unfold ResidentUSize.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals exact hasExtImport_of_contains_filter h (not_contains_of_filter_subset hNot)
    exact hP out ok'

/-- The minimal helper list for `StringCmpDecl` (each helper calls only helpers in this list). -/
def stringCmpAll (n : Name) : List FwFunction :=
  if n == ``String.compare then ResidentString.stringCompareFunction :: stringCompareDeps
  else if n == ``String.decEq then ResidentString.stringDecEqFunction :: stringDecisionDeps
  else ResidentString.stringDecidableLTFunction :: stringDecisionDeps

private theorem stringCmpAll_sub_stringReadHelpers {n : Name} (hDecl : StringCmpDecl n) :
    ∀ f ∈ stringCmpAll n, f ∈ stringReadHelpers n := by
  intro f hf
  rcases hDecl with rfl | rfl | rfl
  · change f ∈ ResidentString.stringCompareFunction :: stringCompareDeps at hf
    simp only [stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [stringReadHelpers]
  · change f ∈ ResidentString.stringDecEqFunction :: stringDecisionDeps at hf
    simp only [stringDecisionDeps, stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [stringReadHelpers]
  · change f ∈ ResidentString.stringDecidableLTFunction :: stringDecisionDeps at hf
    simp only [stringDecisionDeps, stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [stringReadHelpers]

private theorem stringCmpAll_invariants {n : Name} (hDecl : StringCmpDecl n) :
    ∀ f ∈ stringCmpAll n, ReadHelperInvariants f := fun f hf =>
  stringReadHelpers_invariants (stringCmp_to_stringRead hDecl) f
    (stringCmpAll_sub_stringReadHelpers hDecl f hf)

theorem mem_addUnique_left {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a b : α}
    (h : a ∈ xs) : a ∈ Fir.Wasm.addUnique xs b := by
  unfold Fir.Wasm.addUnique
  split
  · exact h
  · exact Array.mem_push_of_mem b h

theorem mem_addUnique_self {α : Type} [BEq α] [LawfulBEq α] (xs : Array α) (b : α) :
    b ∈ Fir.Wasm.addUnique xs b := by
  unfold Fir.Wasm.addUnique
  split
  · next hC => exact Array.mem_of_contains_eq_true hC
  · exact Array.mem_push_self

theorem mem_if_addUnique_left {α : Type} [BEq α] [LawfulBEq α] {c : Bool} {xs : Array α} {a b : α}
    (h : a ∈ xs) : a ∈ (if c then Fir.Wasm.addUnique xs b else xs) := by
  split <;> [exact mem_addUnique_left h; exact h]

open private internalizeSelected from Fir.Wasm.Emit.ResidentString in
private theorem stringOpAvailable_installs_of_hasExtImport {n : Name} (hDecl : StringCmpDecl n)
    {m out : FwModule} (hImp : HasExtImport n m)
    (ok : applyStep false .stringOperationsAvailable m = .ok out) :
    ∀ d ∈ stringCmpAll n, Rooted out.functions d := by
  have hInDecl : n ∈ ResidentString.availableExternalDeclarations := by
    rcases hDecl with rfl | rfl | rfl <;> decide +kernel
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
  have hBase : ∀ f ∈ stringCompareDeps, ∃ g ∈ out.functions, Same f g := by
    intro f hf
    simp only [stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      exact ⟨_, hHasInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
  have hImplMem : ∀ d ∈ ds, ResidentString.externalName d ∈ implementationHelperNames ds := by
    intro d hd
    unfold implementationHelperNames
    dsimp only
    repeat' apply mem_if_addUnique_left
    exact Array.mem_map_of_mem hd
  have hImplCmp : (ds.contains ``String.decEq || ds.contains ``String.decidableLT) = true →
      ResidentString.externalName ``String.compare ∈ implementationHelperNames ds := by
    intro hOr
    unfold implementationHelperNames
    dsimp only
    apply mem_if_addUnique_left
    apply mem_if_addUnique_left
    apply mem_if_addUnique_left
    simp only [hOr, ↓reduceIte]
    exact mem_addUnique_self (α := Name) _ _
  have hCmpIn : ∃ g ∈ out.functions, Same ResidentString.stringCompareFunction g := by
    have hC : (implementationHelperNames ds).contains
        ResidentString.stringCompareFunction.name = true := by
      rcases hDecl with rfl | rfl | rfl
      · exact Array.contains_iff_exists_mem_beq.mpr
          ⟨_, hImplMem _ hInDs, beq_self_eq_true _⟩
      · exact Array.contains_iff_exists_mem_beq.mpr
          ⟨_, hImplCmp (by rw [hDsContains]; rfl), beq_self_eq_true _⟩
      · exact Array.contains_iff_exists_mem_beq.mpr
          ⟨_, hImplCmp (by rw [hDsContains, Bool.or_true]), beq_self_eq_true _⟩
    exact ⟨_, hHasExt _ (by simp [ResidentString.externalFunctions]) hC, .refl _⟩
  have hOwnIn : ∃ g ∈ out.functions, Same (stringCmpHelper n) g := by
    have hC : (implementationHelperNames ds).contains (stringCmpHelper n).name = true := by
      rw [stringCmp_helper_name hDecl]
      exact Array.contains_iff_exists_mem_beq.mpr ⟨_, hImplMem _ hInDs, beq_self_eq_true _⟩
    have hMemExt : stringCmpHelper n ∈ ResidentString.externalFunctions := by
      rcases hDecl with rfl | rfl | rfl <;> simp [stringCmpHelper, ResidentString.externalFunctions]
    exact ⟨_, hHasExt _ hMemExt hC, .refl _⟩
  have hHasAll : Has out.functions (stringCmpAll n) := by
    intro f hf
    rcases hDecl with rfl | rfl | rfl
    · change f ∈ ResidentString.stringCompareFunction :: stringCompareDeps at hf
      rcases List.mem_cons.mp hf with rfl | hD
      · exact hCmpIn
      · exact hBase f hD
    · change f ∈ ResidentString.stringDecEqFunction :: stringDecisionDeps at hf
      rcases List.mem_cons.mp hf with rfl | hD1
      · exact hOwnIn
      · rcases List.mem_cons.mp hD1 with rfl | hD
        · exact hCmpIn
        · exact hBase f hD
    · change f ∈ ResidentString.stringDecidableLTFunction :: stringDecisionDeps at hf
      rcases List.mem_cons.mp hf with rfl | hD1
      · exact hOwnIn
      · rcases List.mem_cons.mp hD1 with rfl | hD
        · exact hCmpIn
        · exact hBase f hD
  have hMemOut : ∀ d ∈ stringCmpAll n, ∃ g ∈ out.functions, g.name = d.name := fun d hd =>
    let ⟨g, hG, hSame⟩ := hHasAll d hd; ⟨g, hG, hSame.name⟩
  have hRootOf : ∀ (f : FwFunction), f ∈ stringCmpAll n →
      Calls (fun nm => ∃ g ∈ out.functions, g.name = nm) f.body → Rooted out.functions f := by
    intro f hf hCalls
    have hInv := stringCmpAll_invariants hDecl f hf
    exact ⟨hHasAll f hf, hInv.settled, hCalls, hInv.helper, hInv.real⟩
  have hInAll : ∀ d ∈ stringCompareDeps, d ∈ stringCmpAll n := by
    intro d hd
    simp only [stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> rcases hDecl with rfl | rfl | rfl <;>
      simp [stringCmpAll, stringDecisionDeps, stringCompareDeps]
  have hCmpInAll : ResidentString.stringCompareFunction ∈ stringCmpAll n := by
    rcases hDecl with rfl | rfl | rfl <;> simp [stringCmpAll, stringDecisionDeps]
  have hCmpRoot : Rooted out.functions ResidentString.stringCompareFunction := by
    refine hRootOf _ hCmpInAll (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
    have hL : declCalls ResidentString.stringCompareFunction.body =
        [ResidentString.validateName, ResidentString.validateName,
         ResidentString.byteLengthName, ResidentString.byteLengthName] := rfl
    rw [hL] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hMemOut _ (hInAll ResidentString.validateFunction (by simp [stringCompareDeps]))
    · exact hMemOut _ (hInAll ResidentString.validateFunction (by simp [stringCompareDeps]))
    · exact hMemOut _ (hInAll ResidentString.byteLengthFunction (by simp [stringCompareDeps]))
    · exact hMemOut _ (hInAll ResidentString.byteLengthFunction (by simp [stringCompareDeps]))
  have hDepRoot : ∀ d ∈ stringCompareDeps, Rooted out.functions d := by
    intro d hd
    have hIn := hInAll d hd
    simp only [stringCompareDeps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
    · refine hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.validateFunction.body =
          [ResidentString.expectedAllocationName] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hMemOut _ (hInAll ResidentString.expectedAllocationFunction (by simp [stringCompareDeps]))
    · exact hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
  intro d hd
  rcases hDecl with rfl | rfl | rfl
  · change d ∈ ResidentString.stringCompareFunction :: stringCompareDeps at hd
    rcases List.mem_cons.mp hd with rfl | hD
    · exact hCmpRoot
    · exact hDepRoot d hD
  · change d ∈ ResidentString.stringDecEqFunction :: stringDecisionDeps at hd
    rcases List.mem_cons.mp hd with rfl | hD1
    · refine hRootOf _ (by simp [stringCmpAll]) (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.stringDecEqFunction.body =
          [ResidentString.externalName ``String.compare] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hMemOut _ hCmpInAll
    · rcases List.mem_cons.mp hD1 with rfl | hD
      · exact hCmpRoot
      · exact hDepRoot d hD
  · change d ∈ ResidentString.stringDecidableLTFunction :: stringDecisionDeps at hd
    rcases List.mem_cons.mp hd with rfl | hD1
    · refine hRootOf _ (by simp [stringCmpAll]) (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.stringDecidableLTFunction.body =
          [ResidentString.externalName ``String.compare] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hMemOut _ hCmpInAll
    · rcases List.mem_cons.mp hD1 with rfl | hD
      · exact hCmpRoot
      · exact hDepRoot d hD

private theorem installPanic_keeps_import {n : Name} (hNe : n ≠ ResidentPanicReport.panicFunction.name)
    {m out : FwModule} (h : HasExtImport n m) (ok : installPanic m = .ok out) :
    HasExtImport n out := by
  have hP : Post (HasExtImport n) (installPanic m) := by
    unfold installPanic
    post
    all_goals first
      | exact h
      | (obtain ⟨imp, hMem, hKey⟩ := h
         refine ⟨imp, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, ?_⟩), hKey⟩
         simp [Fir.Wasm.Import.operation?, Fir.Wasm.Import.declaration?, hKey, hNe])
  exact hP out ok

open private validateOutput from Fir.Wasm.Emit.ResidentPanicReport in
/-- `installFunctions` preserves external imports. -/
theorem installFunctions_keeps_import {n : Name} (hNe : n ≠ ResidentPanicReport.panicFunction.name)
    {cfg : ResidentPanicReport.Config} {m p : FwModule} {d : ResidentPanicReport.Descriptor}
    (h : HasExtImport n m) (ok : ResidentPanicReport.installFunctions cfg m = .ok (p, d)) :
    HasExtImport n p := by
  unfold ResidentPanicReport.installFunctions at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  split at ok
  · dsimp only at ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨desc, _, ok⟩ := bind_ok ok
    obtain ⟨m1, hPan, ok⟩ := bind_ok ok
    obtain ⟨res, hVal, ok⟩ := bind_ok ok
    cases ok
    have h1 := installPanic_keeps_import hNe h hPan
    have hEq := validateOutput_preservesImports _ p hVal
    obtain ⟨imp, hMem, hKey⟩ := h1
    exact ⟨imp, by rw [hEq]; exact hMem, hKey⟩
  · simp [throw, Except.bind, bind] at ok

private theorem routeOne_preserves_imports (m : FwModule) (nm : Name) :
    ∀ out, routeOne m nm = .ok out → out.imports = m.imports := by
  intro out ok
  unfold routeOne at ok
  peel ok
  all_goals (cases ok; rfl)

private theorem route_preserves_imports {m out : FwModule} {exports : Array Name}
    (ok : CachedExport.route m exports = .ok out) : out.imports = m.imports := by
  unfold CachedExport.route at ok
  rw [← Array.foldlM_toList] at ok
  have hList : ∀ (xs : List Name) (a b : FwModule),
      xs.foldlM routeOne a = .ok b → b.imports = a.imports := by
    intro xs
    induction xs with
    | nil => intro a b h; cases h; rfl
    | cons x tl ih =>
      intro a b h
      simp only [List.foldlM_cons] at h
      obtain ⟨mid, h1, h2⟩ := bind_ok h
      exact (ih mid b h2).trans (routeOne_preserves_imports a x mid h1)
  exact hList exports.toList m out ok

/-- `Linker.Front` preserves external imports. -/
theorem front_keeps_import {n : Name} {policy : ResidentLinker.Policy} {p s : FwModule}
    (h : HasExtImport n p) (front : Linker.Front policy p s) : HasExtImport n s := by
  obtain ⟨routed, hRoute, hTails, _⟩ := front
  have hR : routed.imports = p.imports := by
    cases hPE : policy.publicExports with
    | none => rw [hPE] at hRoute; exact hRoute ▸ rfl
    | some exports =>
      rw [hPE] at hRoute
      exact route_preserves_imports hRoute
  have hImpRouted : HasExtImport n routed := by
    obtain ⟨imp, hMem, hKey⟩ := h
    exact ⟨imp, by rw [hR]; exact hMem, hKey⟩
  have hImpMid : HasExtImport n (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed) := by
    split
    · exact hasExtImport_of_runtime_filter hImpRouted _
    · exact hImpRouted
  have hTailEq : s.imports = (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed).imports := by
    rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl <;> rfl
  obtain ⟨imp, hMem, hKey⟩ := hImpMid
  exact ⟨imp, by rw [hTailEq]; exact hMem, hKey⟩

/-- Pre-string steps in `closedApplicationAvailablePolicy`: either in `commonSteps` or one of the
11 pre-string family steps. -/
def PreStringStep (s : ResidentLinker.Step) : Prop :=
  s ∈ ResidentLinker.commonSteps.toList ∨ PreStringFamilyStep s

theorem outside_preString_keeps_import {n : Name} (outside : OutsidePreString n)
    {s : ResidentLinker.Step} (hPre : PreStringStep s)
    {m out : FwModule} (h : HasExtImport n m) (ok : applyStep false s m = .ok out) :
    HasExtImport n out :=
  hPre.elim (fun hC => common_keeps_import outside.1 hC h ok)
    (fun hF => preStringFamily_keeps_import outside hF h ok)

theorem preStringStep_keeps_import {n : Name} (hDecl : StringReadDecl n)
    {s : ResidentLinker.Step} (hPre : PreStringStep s)
    {m out : FwModule} (h : HasExtImport n m) (ok : applyStep false s m = .ok out) :
    HasExtImport n out :=
  outside_preString_keeps_import (stringRead_outside hDecl) hPre h ok

theorem plan_probed_helper_local {xs : Array ResidentLinker.Step}
    {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult xs m out p plan)
    (light : ∀ s ∈ xs, isTailCallStep s = false)
    {nm : Name} (helper : isHelper nm = true)
    (hIn : ∃ g ∈ p.functions, g.name = nm) :
    ∃ g ∈ out.functions, g.name = nm := by
  have names : Names m.functions out.functions := by
    obtain ⟨fs, mapped, eq⟩ := r.functions
    intro f mem
    obtain ⟨g, at_, one⟩ := mapM_image mapped f mem
    exact ⟨g, by rw [eq]; exact Array.mem_append_left _ at_,
      (Linker.rewriteFunctionBatch_keeps (plan_stays r mem) one).name⟩
  have track := steps_track (W := fun _ => False) xs.toList
    (fun s mem => ⟨light s (by simpa using mem), fun _ h => h.elim⟩) (probeModule m) p r.steps
  obtain ⟨g, mem, name⟩ := hIn
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  obtain ⟨fs, _, eq⟩ := r.functions
  rcases Nat.lt_trichotomy i m.functions.size with small | rfl | big
  · obtain ⟨g', there, link⟩ := track i { m.functions[i] with body := [] } (by
      simp only [probeModule]; rw [Array.getElem?_push_lt (by simpa using small)]; simp)
    rw [Array.getElem?_eq_getElem lt] at there
    cases there
    obtain ⟨k, mem, same⟩ := names _ (Array.getElem_mem small)
    exact ⟨k, mem, same.trans (link.name.symm.trans name)⟩
  · have := r.probe
    rw [getElem!_pos p.functions _ lt, name] at this
    rw [this] at helper
    exact absurd helper (by decide +kernel)
  · refine ⟨_, ?_, name⟩
    rw [eq]
    refine Array.mem_append_right _ (Array.mem_iff_getElem.mpr
      ⟨i - (m.functions.size + 1), by simp; omega, ?_⟩)
    rw [Array.getElem_extract]
    congr 1; omega

theorem plan_rooted_of_probe_local {xs : Array ResidentLinker.Step}
    {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult xs m out p plan)
    (light : ∀ s ∈ xs, isTailCallStep s = false)
    {f : FwFunction} (root : Rooted p.functions f) :
    Rooted out.functions f := by
  refine ⟨?_, root.settled, ?_, root.helper, root.real⟩
  · exact plan_new r (fs := [f])
      (fun k mem => by rw [List.mem_singleton.mp mem]; exact root.here)
      (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨root.real, root.helper⟩)
      f (by simp)
  · have hCalls : Calls (fun nm => isHelper nm = true ∧ ∃ g ∈ p.functions, g.name = nm) f.body :=
      Calls.and f.body root.settled.calls root.calls
    exact hCalls.imp (fun nm ⟨hH, hIn⟩ => plan_probed_helper_local r light hH hIn) _

/-- `PlanResult` preserves `Rooted` helpers already in `m`. -/
theorem plan_keeps_rooted {xs : Array ResidentLinker.Step}
    {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult xs m out p plan)
    (light : ∀ s ∈ xs, isTailCallStep s = false)
    {f : FwFunction} (root : Rooted m.functions f) :
    Rooted out.functions f := by
  have st := plan_stage_of (I := fun _ _ => True) (G := fun _ _ _ => False) (D := fun _ => False)
    PlanInvariant.any [] (fun s mem => ⟨light s mem, fun _ h => h.elim⟩) trivial r 0
  exact st.roots f root

/-- A plan preserves an import when each of its steps does. The probe
starts with the real imports, and only runtime imports can be removed
when the plan is materialized. -/
theorem plan_keeps_import_of {n : Name} {before : ResidentLinker.Step → Prop}
    (keep : ∀ {s}, before s → ∀ {m out : FwModule}, HasExtImport n m →
      applyStep false s m = .ok out → HasExtImport n out)
    {xs : Array ResidentLinker.Step} {m out : FwModule}
    (hPre : ∀ s ∈ xs, before s)
    (hImp : HasExtImport n m)
    (ok : applyPersistentPlan xs m = .ok out) : HasExtImport n out := by
  have hSteps : ∀ (steps : List ResidentLinker.Step) {a b : FwModule},
      (∀ s ∈ steps, before s) → HasExtImport n a →
      applySteps false steps a = .ok b → HasExtImport n b := by
    intro steps
    induction steps with
    | nil => intro a b _ h ok; rw [applySteps] at ok; cases ok; exact h
    | cons s tl ih =>
      intro a b hP h ok
      rw [applySteps] at ok
      obtain ⟨mid, h1, h2⟩ := bind_ok ok
      exact ih (fun t ht => hP t (List.mem_cons_of_mem s ht))
        (keep (hP s (by simp)) h h1) h2
  unfold applyPersistentPlan at ok
  split at ok
  · cases ok; exact hImp
  · split at ok
    · simp [throw, Except.bind, bind] at ok
    · dsimp only at ok
      obtain ⟨planned, okSteps, ok⟩ := bind_ok ok
      have hPlanned := hSteps xs.toList (fun s hs => hPre s (by simpa using hs))
        (a := probeModule m) hImp okSteps
      refine (show Post (HasExtImport n) _ from ?_) out ok
      post
      exact hasExtImport_of_runtime_filter hPlanned _

/-- Steps before an installing step must preserve the import. -/
def WaitingFor (n : Name) (before : ResidentLinker.Step → Prop)
    (xs : List ResidentLinker.Step) (m : FwModule) : Prop :=
  (∀ s ∈ xs, before s) ∧ HasExtImport n m

theorem waitingFor_invariant {before : ResidentLinker.Step → Prop} {n : Name}
    (keep : ∀ {s}, before s → ∀ {m out : FwModule}, HasExtImport n m →
      applyStep false s m = .ok out → HasExtImport n out) :
    PlanInvariant (WaitingFor n before) where
  probe h := h
  step _ h ok := ⟨(List.forall_mem_cons.mp h.1).2,
    keep (List.forall_mem_cons.mp h.1).1 h.2 ok⟩
  plan _ h ok := ⟨(List.forall_mem_append.mp h.1).2,
    plan_keeps_import_of keep (fun s mem => (List.forall_mem_append.mp h.1).1 s
      (Array.mem_toList_iff.mpr mem)) h.2 ok⟩
  tails _ _ h := ⟨(List.forall_mem_cons.mp h.1).2, h.2⟩

/-- A family supplies its installation proof and the facts needed on entry.
The existing plan invariant transports those facts until the installing step. -/
structure HelperPlan (group : List FwFunction) (target : ResidentLinker.Step)
    (ready : List ResidentLinker.Step → FwModule → Prop) : Prop extends PlanInvariant ready where
  plain : isTailCallStep target = false
  uncached : target ≠ .cacheSets
  install : ∀ {m out : FwModule}, ready [] m →
    applyStep false target m = .ok out → ∀ d ∈ group, Rooted out.functions d

namespace HelperPlan
variable {group : List FwFunction} {target : ResidentLinker.Step}
    {ready : List ResidentLinker.Step → FwModule → Prop}

private theorem steps (route : HelperPlan group target ready)
    (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false) :
    ∀ {m out : FwModule},
      applySteps false steps m = .ok out →
      ∀ pre post, steps = pre ++ target :: post →
        ready pre m →
        ∀ d ∈ group, Rooted out.functions d := by
  induction steps with
  | nil =>
    intro m out ok pre _ hEq _
    cases pre <;> simp at hEq
  | cons s xs ih =>
    intro m out ok pre post hEq hM
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have lightRest : ∀ t ∈ xs, isTailCallStep t = false := fun t ht => light t (List.mem_cons_of_mem s ht)
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hRootA := route.install hM first
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨lightRest t mem, fun _ h => h.elim⟩) a out rest
      exact fun d hd => (hRootA d hd).next track.stay track.names
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hA := route.step (light s (by simp)) hM first
      exact ih lightRest rest pre' post rfl hA

/-- While planning, the installing step is either ahead of us or the whole
group is already rooted. A probe erases bodies, so rootedness is transported
through a completed batch on the real module. -/
private def Progress (group : List FwFunction) (target : ResidentLinker.Step)
    (ready : List ResidentLinker.Step → FwModule → Prop) (xs : List ResidentLinker.Step)
    (m : FwModule) : Prop :=
  (∃ pre post, xs = pre ++ target :: post ∧ ready pre m) ∨ ∀ d ∈ group, Rooted m.functions d

private theorem run (route : HelperPlan group target ready) :
    RunInvariant (Progress group target ready) where
  cache := by
    intro xs m out progress ok
    rcases progress with ⟨pre, post, split, h⟩ | present
    · cases pre with
      | nil => exact (route.uncached (List.cons.inj split).1.symm).elim
      | cons s pre =>
        obtain ⟨rfl, rest⟩ := List.cons.inj split
        exact .inl ⟨pre, post, rest, route.step rfl h ok⟩
    · obtain ⟨_, stage, _, _⟩ := cache_stage_marked (G := fun _ _ _ => False) (D := fun _ => False)
        (fun _ x => x.elim) ok 0
      exact .inr fun d hd => stage.roots d (present d hd)
  tails := by
    intro s xs m k tail progress
    rcases progress with ⟨pre, post, split, h⟩ | present
    · cases pre with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj split
        simp [route.plain] at tail
      | cons p pre =>
        obtain ⟨rfl, rest⟩ := List.cons.inj split
        exact .inl ⟨pre, post, rest, route.tails k tail h⟩
    · have stage := tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k m
      exact .inr fun d hd => stage.roots d (present d hd)
  plan := by
    intro pending xs m out light progress ok
    rcases progress with ⟨pre, post, split, h⟩ | present
    · rcases List.append_eq_append_iff.mp split with ⟨rest, rfl, next⟩ | ⟨rest, batch, next⟩
      · exact .inl ⟨rest, post, next, route.plan light h ok⟩
      rcases List.append_eq_cons_iff.mp next.symm with ⟨rfl, next⟩ | ⟨after, rfl, _⟩
      · exact .inl ⟨[], post, next.symm, route.plan (ss := []) light (by simpa [batch] using h) ok⟩
      right
      rcases persistentPlan pending m out ok with ⟨empty, rfl⟩ | ⟨p, plan, r⟩
      · simp [Array.isEmpty_iff.mp empty] at batch
      have rooted := route.steps pending.toList (fun s hs => light s (by simpa using hs))
        r.steps pre after batch (route.probe h)
      exact fun d hd => plan_rooted_of_probe_local r light (rooted d hd)
    · right
      rcases persistentPlan pending m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
      · exact present
      · exact fun d hd => plan_keeps_rooted r light (present d hd)

end HelperPlan

/-- The state after installing the panic reporter and applying the front of the linker. -/
def FrontReady (art : BinaryArtifact) (entries : Array Name) (P : FwModule → Prop) : Prop :=
  ∀ {p s : FwModule} {d : ResidentPanicReport.Descriptor},
    ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d) →
    Linker.Front { ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
        (entries.map Fir.Wasm.Symbol.binaryName) with
        publicExports := (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
          (entries.map Fir.Wasm.Symbol.binaryName)).publicExports.map (·.push ResidentPanicReport.resetName) } p s →
    P s

theorem import_ready {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {nm : Name}
    (hNePanic : nm ≠ ResidentPanicReport.panicFunction.name)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external nm) :
    FrontReady art entries (HasExtImport nm) := by
  intro p s d hInst hFront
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
  exact front_keeps_import (installFunctions_keeps_import hNePanic hImpPrep hInst) hFront

/-- All plan proofs use the same path from compilation through pruning,
bound installation and the reporter's reserved memory. -/
theorem HelperPlan.compiled {group : List FwFunction} {target : ResidentLinker.Step}
    {ready : List ResidentLinker.Step → FwModule → Prop}
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (route : HelperPlan group target ready)
    (inv : ∀ f ∈ group, ReadHelperInvariants f)
    (placed : ∃ pre post, (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList = pre ++ target :: post ∧
      FrontReady art entries (ready pre))
    (compiled : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions group := by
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
  obtain ⟨pre, post, split, seed⟩ := placed
  have hRootX : ∀ u ∈ group, Rooted x.functions u := by
    have progress := planned_run route.run s.functions.size _ #[] (by simp) s x
      (.inl ⟨pre, post, by simpa using split, seed hInst hFront⟩) hSteps
    rcases progress with ⟨pre, post, impossible, _⟩ | rooted
    · cases pre <;> cases impossible
    · exact rooted
  obtain ⟨ρ, moves, _⟩ := FirTalos.Linker.last_places hEnding
  intro u hu there
  have hInv := inv u hu
  obtain ⟨g, memG, sameG⟩ := (hRootX u hu).here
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

/-- The family-specific obligations for an import handled by one resident
step. Earlier steps keep the import. The installing step yields the entire
helper group with all its callees. -/
structure ImportPlan (n : Name) (group : List FwFunction) (target : ResidentLinker.Step)
    (before : ResidentLinker.Step → Prop) : Prop where
  plain : isTailCallStep target = false
  uncached : target ≠ .cacheSets
  keep : ∀ {s}, before s → ∀ {m out : FwModule}, HasExtImport n m →
    applyStep false s m = .ok out → HasExtImport n out
  install : ∀ {m out : FwModule}, HasExtImport n m →
    applyStep false target m = .ok out → ∀ d ∈ group, Rooted out.functions d

/-- Recover a complete resident group from the actual source import.
This follows the probe, the plan, pruning, and report placement once for
all single-step helper groups. -/
theorem ImportPlan.compiled {group : List FwFunction} {target : ResidentLinker.Step}
    {before : ResidentLinker.Step → Prop} {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {nm : Name}
    (route : ImportPlan nm group target before)
    (inv : ∀ f ∈ group, ReadHelperInvariants f)
    (hNePanic : nm ≠ ResidentPanicReport.panicFunction.name)
    (placed : ∃ pre post, (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList = pre ++ target :: post ∧
      ∀ st ∈ pre, before st)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external nm) :
    Kept art.linked.functions group := by
  have plan : HelperPlan group target (WaitingFor nm before) :=
    ⟨waitingFor_invariant route.keep, route.plain, route.uncached, fun h => route.install h.2⟩
  obtain ⟨pre, post, split, earlier⟩ := placed
  exact plan.compiled inv ⟨pre, post, split,
    fun inst front => ⟨earlier, import_ready hNePanic compiled srcAt key inst front⟩⟩ compiled

theorem names_after_step {s : ResidentLinker.Step} {m out : FwModule}
    (light : isTailCallStep s = false)
    (ok : applyStep false s m = .ok out) :
    Names m.functions out.functions := by
  have hSteps : applySteps false [s] m = .ok out := by
    rw [applySteps, ok]; rfl
  have track := steps_track (W := fun _ => False) [s]
    (fun t mem => ⟨by rw [List.mem_singleton.mp mem]; exact light, fun _ x => x.elim⟩) m out hSteps
  exact track.names

theorem applyStep_keeps_name {s : ResidentLinker.Step} {m out : FwModule} {nm : Name}
    (light : isTailCallStep s = false)
    (hIn : ∃ g ∈ m.functions, g.name = nm)
    (ok : applyStep false s m = .ok out) :
    ∃ g ∈ out.functions, g.name = nm := by
  obtain ⟨g, memG, eqG⟩ := hIn
  obtain ⟨g', memG', nameEq⟩ := names_after_step light ok g memG
  exact ⟨g', memG', nameEq.trans eqG⟩

/-- Numeric helpers installed together, independently of any external import. -/
structure NumericGroup (deps : List FwFunction) : Prop where
  inv : ∀ d ∈ deps, ReadHelperInvariants d
  install : ∀ {m out : FwModule}, applyStep false .numericAvailable m = .ok out →
    ∀ d ∈ deps, Rooted out.functions d

namespace NumericGroup

variable {deps : List FwFunction} {earlier : ResidentLinker.Step → Prop}

/-- A dependency has already been installed or is still to be supplied by the
numeric step. Only the names need to survive the probe's omission of bodies. -/
def Ready (deps : List FwFunction) (earlier : ResidentLinker.Step → Prop)
    (xs : List ResidentLinker.Step) (m : FwModule) : Prop :=
  (∃ pre post, xs = pre ++ .numericAvailable :: post ∧ ∀ t ∈ pre, earlier t) ∨
    ∀ d ∈ deps, ∃ g ∈ m.functions, g.name = d.name

private theorem next {s : ResidentLinker.Step} {xs : List ResidentLinker.Step} {m : FwModule}
    (ready : Ready deps earlier (s :: xs) m) (later : s ≠ .numericAvailable) : Ready deps earlier xs m := by
  refine ready.imp_left ?_
  rintro ⟨pre, post, split, before⟩
  cases pre with
  | nil => exact (later (List.cons.inj split).1).elim
  | cons p pre =>
    exact ⟨pre, post, (List.cons.inj split).2, (List.forall_mem_cons.mp before).2⟩

theorem Ready.atTarget {s : ResidentLinker.Step} {xs : List ResidentLinker.Step} {m : FwModule}
    (ready : Ready deps earlier (s :: xs) m) (later : s ≠ .numericAvailable) (atTarget : ¬ earlier s) :
    ∀ d ∈ deps, ∃ g ∈ m.functions, g.name = d.name := by
  refine ready.resolve_left ?_
  rintro ⟨pre, post, split, before⟩
  cases pre with
  | nil => exact later (List.cons.inj split).1
  | cons p pre => exact atTarget ((List.cons.inj split).1.symm ▸ (List.forall_mem_cons.mp before).1)

private theorem names {m out : FwModule} {xs : List ResidentLinker.Step}
    (move : Names m.functions out.functions) (ready : Ready deps earlier xs m) : Ready deps earlier xs out := by
  refine ready.imp_right fun all d hd => ?_
  obtain ⟨f, mem, named⟩ := all d hd
  obtain ⟨g, there, eq⟩ := move f mem
  exact ⟨g, there, eq.trans named⟩

private theorem probe {m : FwModule} {xs : List ResidentLinker.Step} (ready : Ready deps earlier xs m) :
    Ready deps earlier xs (probeModule m) := by
  refine names ?_ ready
  intro f mem
  exact ⟨{ f with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem mem), rfl⟩

private theorem step (num : NumericGroup deps) {m out : FwModule}
    {s : ResidentLinker.Step} {xs : List ResidentLinker.Step}
    (light : isTailCallStep s = false) (ready : Ready deps earlier (s :: xs) m)
    (ok : applyStep false s m = .ok out) :
    Ready deps earlier xs out := by
  by_cases now : s = .numericAvailable
  · subst s
    right
    intro d hd
    obtain ⟨g, mem, same⟩ := (num.install ok d hd).here
    exact ⟨g, mem, same.name⟩
  exact names (names_after_step light ok) (next ready now)

private theorem steps (num : NumericGroup deps) (pending : List ResidentLinker.Step)
    {xs : List ResidentLinker.Step} {m out : FwModule}
    (light : ∀ s ∈ pending, isTailCallStep s = false)
    (ready : Ready deps earlier (pending ++ xs) m)
    (ok : applySteps false pending m = .ok out) :
    Ready deps earlier xs out := by
  induction pending generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact ready
  | cons s rest ih =>
    rw [applySteps] at ok
    obtain ⟨mid, first, more⟩ := bind_ok ok
    exact ih (fun t ht => light t (List.mem_cons_of_mem s ht))
      (num.step (light s (by simp)) ready first) more

theorem input (num : NumericGroup deps) (earlier : ResidentLinker.Step → Prop) :
    PlanInvariant (Ready deps earlier) where
  probe := probe
  step l h ok := num.step l h ok
  plan := by
    intro pending xs m out light ready ok
    rcases persistentPlan pending m out ok with ⟨empty, rfl⟩ | ⟨p, plan, r⟩
    · simpa [Array.isEmpty_iff.mp empty] using ready
    have progress := num.steps pending.toList (fun s hs => light s (by simpa using hs))
      (probe ready) r.steps
    exact progress.imp_right fun there d hd =>
      plan_probed_helper_local r light (num.inv d hd).helper (there d hd)
  tails := by
    intro s xs m k isTail ready
    have ne : ResidentLinker.Step.numericAvailable ≠ s := by
      rintro rfl
      simp [isTailCallStep] at isTail
    exact names (tails_stage (G := fun _ _ _ => False) (D := fun _ => False) k m).names
      (next ready (Ne.symm ne))

/-- All programs get the same unconditionally installed numeric group. -/
theorem compiled {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (num : NumericGroup deps) (compiled : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions deps := by
  have plan : HelperPlan deps .numericAvailable (fun _ _ => True) :=
    ⟨PlanInvariant.any, rfl, nofun, fun _ ok => num.install ok⟩
  have present : ResidentLinker.Step.numericAvailable ∈
      (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
        (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps]
  obtain ⟨pre, post, split⟩ := List.append_of_mem present
  exact plan.compiled num.inv ⟨pre, post, split, fun _ _ => trivial⟩ compiled

/-- A later imported helper can call the numeric helpers. Both sets of
functions are kept by the same plan traversal. -/
theorem followedBy {group : List FwFunction} {target : ResidentLinker.Step}
    {before : ResidentLinker.Step → Prop} {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {nm : Name}
    (num : NumericGroup deps)
    (plain : isTailCallStep target = false) (uncached : target ≠ .cacheSets)
    (keep : ∀ {s}, before s → ∀ {m out : FwModule}, HasExtImport nm m →
      applyStep false s m = .ok out → HasExtImport nm out)
    (install : ∀ {m out : FwModule}, HasExtImport nm m →
      (∀ d ∈ deps, ∃ g ∈ m.functions, g.name = d.name) →
      applyStep false target m = .ok out → ∀ d ∈ group, Rooted out.functions d)
    (inv : ∀ f ∈ group, ReadHelperInvariants f)
    (quiet : nm ≠ ResidentPanicReport.panicFunction.name)
    (placed : ∃ pre post, (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList = pre ++ target :: post ∧
      (∀ st ∈ pre, before st) ∧ ResidentLinker.Step.numericAvailable ∈ pre)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external nm) :
    Kept art.linked.functions (group ++ deps) := by
  have plan : HelperPlan group target
      (fun xs m => WaitingFor nm before xs m ∧ Ready deps (fun _ => True) xs m) :=
    { toPlanInvariant := (waitingFor_invariant keep).and (num.input _)
      plain, uncached
      install := fun h ok => install h.1.2 (h.2.resolve_left (by rintro ⟨p, q, e, _⟩; cases p <;> cases e)) ok }
  obtain ⟨pre, post, split, earlier, numeric⟩ := placed
  obtain ⟨p, q, e⟩ := List.append_of_mem numeric
  have kept := plan.compiled inv ⟨pre, post, split,
    fun inst front => ⟨⟨earlier, import_ready quiet compiled srcAt key inst front⟩, .inl ⟨p, q, e, fun _ _ => trivial⟩⟩⟩ compiled
  intro f mem
  rcases List.mem_append.mp mem with left | right
  · exact kept f left
  · exact num.compiled compiled f right

/-- The selected policy installs the numeric dependencies before either
trusted reader and omits the corresponding checked passes. -/
def BeforeReads (deps : List FwFunction) : StepInv := fun _ xs m =>
  (∀ s ∈ xs, s ≠ .byteArraysAvailable ∧ s ≠ .stringOperations) ∧
  Ready deps (fun s => s ≠ .byteArraysTrustedAvailable ∧ s ≠ .stringOperationsAvailable) xs m

theorem beforeReads (num : NumericGroup deps) (source : FwModule) :
    PlanInvariant (BeforeReads deps source) := by
  refine PlanInvariant.and ?_ (num.input _)
  exact {
    probe := fun h => h
    step := fun _ h _ => (List.forall_mem_cons.mp h).2
    tails := fun _ _ h => (List.forall_mem_cons.mp h).2
    plan := fun _ h _ => (List.forall_mem_append.mp h).2 }

theorem beforeReads_start {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (_ : compileBinaryArtifact program entries = .ok art)
    (_ : ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d))
    (_ : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    BeforeReads deps (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s := by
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
  refine ⟨?_, .inl ⟨_, _, hSplitNum, ?_⟩⟩
  · intro st hMem
    rw [hSplitNum] at hMem
    rcases List.mem_append.mp hMem with hC | hF
    · unfold ResidentLinker.availableCommonSteps at hC
      have hIn := (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
      constructor <;> (intro hEq; subst hEq; simp [ResidentLinker.commonSteps] at hIn)
    · constructor <;> (intro hEq; subst hEq; simp at hF)
  · intro st hIn
    unfold ResidentLinker.availableCommonSteps at hIn
    have hC := (Array.mem_filter.mp (Array.mem_toList_iff.mp hIn)).1
    constructor <;> (intro eq; subst eq; simp [ResidentLinker.commonSteps] at hC)

end NumericGroup

/-- The selected string step follows the numeric helpers. -/
theorem string_placement (source : FwModule) (entries : Array Name) :
    ∃ pre post, (ResidentLinker.closedApplicationAvailablePolicy (prepare source)
        (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
        pre ++ .stringOperationsAvailable :: post ∧
      (∀ st ∈ pre, PreStringStep st) ∧ ResidentLinker.Step.numericAvailable ∈ pre := by
  have hSplit : (ResidentLinker.closedApplicationAvailablePolicy (prepare source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((ResidentLinker.availableCommonSteps (prepare source)).toList ++
        [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
         .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
         .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable]) ++
      .stringOperationsAvailable ::
      [.hashAvailable, .nameAvailable, .stringLiterals, .fallbacksAvailable,
       .directSelfTailCallsAvailable] := by
    simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps,
      Array.toList_append, List.append_assoc]
  have hPreAll : ∀ st ∈ (ResidentLinker.availableCommonSteps (prepare source)).toList ++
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
  exact ⟨_, _, hSplit, hPreAll, by simp⟩

/-- A string-family helper whose implementation is determined by this step. -/
theorem compiled_stringGroup_kept {group : List FwFunction}
    {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {nm : Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row) (key : row.key = .external nm)
    (outside : OutsidePreString nm)
    (quiet : nm ≠ ResidentPanicReport.panicFunction.name)
    (install : ∀ {m out : FwModule}, HasExtImport nm m →
      applyStep false .stringOperationsAvailable m = .ok out →
      ∀ d ∈ group, Rooted out.functions d)
    (inv : ∀ f ∈ group, ReadHelperInvariants f) :
    Kept art.linked.functions group := by
  obtain ⟨pre, post, hSplit, hPreAll, _⟩ := string_placement art.source entries
  have route : ImportPlan nm group .stringOperationsAvailable PreStringStep :=
    ⟨rfl, nofun, outside_preString_keeps_import outside, install⟩
  exact route.compiled inv quiet ⟨_, _, hSplit, hPreAll⟩ compiled srcAt key

/-- **Compiled dependency shipping for `String.{compare, decEq, decidableLT}`:**
whenever `compileBinaryArtifact` succeeds on a module with an external import for
`nm ∈ {String.compare, String.decEq, String.decidableLT}`, every helper in `stringCmpAll nm`
(hence `stringCompareDeps` / `stringDecisionDeps`) is shipped intact (`Kept`) in `art.linked.functions`. -/
theorem compiled_stringCmp_kept_deps {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {nm : Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external nm)
    (hDecl : StringCmpDecl nm) :
    Kept art.linked.functions (stringCmpAll nm) := by
  exact compiled_stringGroup_kept compiled srcAt key
    (stringRead_outside (stringCmp_to_stringRead hDecl))
    (by rcases hDecl with rfl | rfl | rfl <;> decide)
    (stringOpAvailable_installs_of_hasExtImport hDecl)
    (stringCmpAll_invariants hDecl)

/-! ## Section 4: Complete `stringCmpEntry` and unified `all` entry -/

/-- **Complete `HelperEntry` for `String.compare`, `String.decEq`, and `String.decidableLT`**
with zero argument conditions in `covers`. -/
noncomputable def stringCmpEntry : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ StringCmpTyped m n
  owns t := ∃ n, t = .declaration n ∧ StringCmpDecl n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.1⟩
  make _ t p fs := ∃ n, t = .declaration n ∧ StringCmpDecl n ∧
    p = [.call (.declaration (stringCmpHelper n).name)] ∧ fs = [stringCmpHelper n]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro _ _ ⟨_, eq, t⟩; cases eq; exact stringCmp_not_flat t.1
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, _, found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨n, _, hDecl, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact (stringCmp_helper_invariants hDecl).free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro _ _ _ _ _ _ _ w prog ⟨_, eq, t⟩; cases eq; exact stringCmp_served.total w prog t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ prog ⟨_, eq, t⟩; cases eq; exact stringCmp_served.related prog t }
  installed := stringCmpInstalled
  operates := by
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
    obtain ⟨_, e, hDecl, call, rfl⟩ := made
    cases e
    obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    refine mode.lift at_ hostAt ?_
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨_, there, move⟩ := moved (stringCmpHelper nm) (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move (stringCmp_helper_invariants hDecl).still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    obtain ⟨_, decl, attr, _, _, found, ext, notPanic, _, _, _, hRet⟩ := typed
    have hOrd := ordinaryExternalImport_of_uint8 (l := l) site.program site.compiled site.imports
      found ext notPanic hRet
    have hDeps := compiled_stringCmp_kept_deps site.compiled srcAt key hDecl
    have hRaw : ScalarHelperOperation (seen art hosted) hosted
        (canonicalLiveTarget mod tables (scalarExternalTarget mod)) nm l (stringCmpHelper nm) := by
      rcases hDecl with rfl | rfl | rfl
      · have hKept : Kept (seen art hosted).linked.functions stringCompareDeps := fun u hu there =>
          hDeps u (by simp [stringCmpAll, hu]) there
        exact @stringCompare_operation mod (seen art hosted) hosted l hKept hOrd
      · have hKept : Kept (seen art hosted).linked.functions stringDecisionDeps := fun u hu there =>
          hDeps u (by simp [stringCmpAll, hu]) there
        exact @stringDecEq_operation mod (seen art hosted) hosted l hKept hOrd
      · have hKept : Kept (seen art hosted).linked.functions stringDecisionDeps := fun u hu there =>
          hDeps u (by simp [stringCmpAll, hu]) there
        exact @stringDecidableLT_operation mod (seen art hosted) hosted l hKept hOrd
    have hIo : (mod.metaOf nm).publicIO = false := site.program.priv nm decl found attr ext notPanic
    have op : ScalarHelperOperation (seen art hosted) hosted
        (typedTarget mod tables (tableHost mod)) nm l (stringCmpHelper nm) :=
      retarget (scalarTarget_agrees_canonicalLive (stringCmp_not_arrayRead hDecl) hIo) hRaw
    exact op site.bytes rfl site.resolved row orig at_ key same adapt func site.frontier store.scalar

/-! ## Section 5: Complete `ByteArray.uget` entry and combined `all` entry -/

def ByteArrayUgetOwn (n : Name) : Prop := n = ``ByteArray.uget

def ByteArrayUgetTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``ByteArray.uget ∧
  ∃ d attr p0 p1 p2,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params = #[p0, p1, p2] ∧ p0.borrow = true ∧
    ImpureType.ofExpr? p1.type = some (.scalar .usize) ∧
    ImpureType.ofExpr? p2.type = some .erased ∧
    ImpureType.ofExpr? d.type = some (.scalar .uint8)

def ByteArrayUgetHelper (n : Name) (f : FwFunction) : Prop :=
  n = ``ByteArray.uget ∧ f = byteArrayUgetTrusted

/-- Step invariant: `.byteArraysAvailable` does not occur in the remaining step list. -/
def NoCheckedByteArrayStep : StepInv := fun _ ss _ =>
  ∀ s ∈ ss, s ≠ .byteArraysAvailable

theorem noCheckedByteArrayStep_invariant (source : FwModule) :
    PlanInvariant (NoCheckedByteArrayStep source) where
  probe h := h
  step _ h _ s hs := h s (List.mem_cons_of_mem _ hs)
  tails _ _ h s hs := h s (List.mem_cons_of_mem _ hs)
  plan _ h _ s hs := h s (List.mem_append_right _ hs)

theorem noCheckedByteArrayStep_start {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (_ : compileBinaryArtifact program entries = .ok art)
    (_ : ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d))
    (_ : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    NoCheckedByteArrayStep (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s := by
  intro step hMem hEq
  subst hEq
  exact closedApplicationAvailablePolicy_no_byteArraysAvailable (prepare art.source)
    (entries.map Fir.Wasm.Symbol.binaryName) hMem

/-- Complete `HelperInstalled` for `ByteArray.uget` over `closedApplicationAvailablePolicy`. -/
def byteArrayUgetInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ ByteArrayUgetOwn n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ ByteArrayUgetOwn n ∧ ByteArrayUgetHelper n f ∧
        p = [.call (.declaration f.name)] ∧ fs = [f]) :=
  .of_steps NoCheckedByteArrayStep (fun _ _ _ => True) noCheckedByteArrayStep_invariant (fun _ => .any)
    (fun ok install front => ⟨noCheckedByteArrayStep_start ok install front, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hOwn⟩ s nc light ss m out ready run
      have hNoChecked : s ≠ .byteArraysAvailable := ready s (by simp)
      have hInst : Installs ByteArrayUgetHelper n s := by
        intro m' out' ok'
        rcases byteArrayRead_installs nc hNoChecked light hOwn m' out' ok' with
          hId | ⟨f, hF, hRoot, hFree, hSl⟩
        · exact .inl hId
        · rcases hF with ⟨hBad, _⟩ | ⟨_, rfl⟩
          · exact absurd (hOwn.symm.trans hBad) (by decide)
          · exact .inr ⟨byteArrayUgetTrusted, ⟨hOwn, rfl⟩, hRoot, hFree, hSl⟩
      exact (StepAt.of_installs hInst run).imp
        fun p fs ⟨f, made, call, eq⟩ => ⟨n, f, rfl, hOwn, made, call, eq⟩)
    (by
      rintro _ _ _ _ _ _ ⟨_, g, _, _, _, _, rfl⟩ _ there
      exact there g rfl)

/-- Complete `Operates` for `ByteArray.uget` against `tableHost`. -/
theorem byteArrayUgetOperates :
    Operates tableHost (fun m t => ∃ n, t = .declaration n ∧ ByteArrayUgetTyped m n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ ByteArrayUgetOwn n ∧ ByteArrayUgetHelper n f ∧
        p = [.call (.declaration f.name)] ∧ fs = [f])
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
  obtain ⟨_, f, e, _, ⟨hNm, rfl⟩, call, rfl⟩ := made
  cases e
  obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
  have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
  refine mode.lift at_ hostAt ?_
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved byteArrayUgetTrusted (by simp) ⟨k, mem, eq'⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move byteArrayUgetTrusted_invariants.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨_, decl, attr, _, _, _, found, ext, notPanic, _, _, _, _, hRet⟩ := typed
  have hOrd := ordinaryExternalImport_of_uint8 (l := l) site.program site.compiled site.imports
    found ext notPanic hRet
  have hIo : (mod.metaOf nm).publicIO = false := site.program.priv nm decl found attr ext notPanic
  subst hNm
  have op : ScalarHelperOperation (seen art hosted) hosted (typedTarget mod tables (tableHost mod))
      ``ByteArray.uget l byteArrayUgetTrusted :=
    retarget (scalarTarget_agrees_live (n := ``ByteArray.uget) rfl hIo)
      (byteArrayUget_trusted_operation (mod := mod) (art := seen art hosted) (hosted := hosted) (l := l)
        hOrd.1 hOrd.2)
  exact op site.bytes rfl site.resolved row orig at_ key same adapt func site.frontier store.scalar

/-- Complete `HelperEntry` constructor for `ByteArray.uget`, parameterized by `Served`. -/
noncomputable def byteArrayUgetEntryOfServed
    (served : Served tablePrimitives tableHost ByteArrayUgetTyped) :
    HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ ByteArrayUgetTyped m n
  owns t := ∃ n, t = .declaration n ∧ ByteArrayUgetOwn n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.1⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ ByteArrayUgetOwn n ∧ ByteArrayUgetHelper n f ∧
    p = [.call (.declaration f.name)] ∧ fs = [f]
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
    rintro _ _ _ _ ⟨_, _, _, _, ⟨_, rfl⟩, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact byteArrayUgetTrusted_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro _ _ _ _ _ _ _ w prog ⟨_, eq, t⟩; cases eq; exact served.total w prog t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ prog ⟨_, eq, t⟩; cases eq; exact served.related prog t }
  installed := byteArrayUgetInstalled
  operates := byteArrayUgetOperates

private theorem checkedValue_usize {v w : Spec.Value .bits32}
    (h : Spec.checkedValue v (.scalar .usize) = .ok w) :
    ∃ i : BitVec 32, v = .scalar (.usize i) := by
  unfold Spec.checkedValue at h
  simp only [show (ImpureType.scalar .usize == .erased || ImpureType.scalar .usize == .void) = false by decide,
    Bool.false_eq_true, ↓reduceIte, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure] at h
  cases hM : v.matchesType (.scalar .usize)
  · simp [hM] at h
  · cases v with
    | scalar sv =>
      cases sv with
      | usize i => exact ⟨i, rfl⟩
      | uint8 _ | uint16 _ | uint32 _ | uint64 _ | float32 _ | float _ => cases hM
    | object ref => cases ref <;> cases hM
    | erased => cases hM

private theorem checkedValue_erased {v w : Spec.Value .bits32}
    (h : Spec.checkedValue v .erased = .ok w) :
    v = .erased ∨ ∃ k hB, v = .object (.tagged k hB) := by
  unfold Spec.checkedValue at h
  simp only [show (ImpureType.erased == .erased || ImpureType.erased == .void) = true by decide,
    ↓reduceIte, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure] at h
  cases hM : (v.loc?.isNone && v.matchesType .tobject)
  · simp [hM] at h
  · cases v with
    | erased => exact .inl rfl
    | object ov =>
      cases ov with
      | tagged k hB => exact .inr ⟨k, hB, rfl⟩
      | heap l => cases hM
    | scalar _ => cases hM

/-- Unconditional `tablePrimitives` / `scalarPrimitives` meaning for `ByteArray.uget` on
every well-formed typed request (accepting both `.erased` and `.tagged` proof arguments
via `Leaf Gone`). -/
theorem byteArrayUget_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : ByteArrayUgetTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ (b : UInt8), ∀ w,
      tablePrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none ∧
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none := by
  obtain ⟨hName, d, attr, p0, p1, p2, found, ext, quiet, ps, hB0, hT1, hT2, hRet⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have hPriv : q.publicIO = false := by
    rw [← io]; exact prog.priv q.name d found attr ext quiet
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
  obtain ⟨t1, w1, hTy1, hChk1⟩ := hEach (p1, v1) (by simp)
  cases Option.some.inj (hT1.symm.trans hTy1)
  obtain ⟨i, rfl⟩ := checkedValue_usize hChk1
  obtain ⟨t2, w2, hTy2, hChk2⟩ := hEach (p2, v2) (by simp)
  cases Option.some.inj (hT2.symm.trans hTy2)
  have hV2 := checkedValue_erased hChk2
  unfold Spec.Request.typed at typed
  rw [hName, hPriv, hArgs] at typed
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes, Spec.provedIndex, beq_self_eq_true,
    Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_or] at typed
  obtain ⟨⟨_, hAll⟩, hRange⟩ := typed
  have hAdm0 : Spec.ArgType.admits h v0 .bytes = true := by
    change ([Spec.ArgType.bytes, .any, .any].zip [v0, .scalar (.usize i), v2]).all
      (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact hAll.1
  obtain ⟨l, c, b, rfl, hCell, hObj⟩ :
      ∃ l c b, v0 = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .byteArray b := by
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
          | byteArray b => exact ⟨l, c, b, rfl, hC, hO⟩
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
    change Spec.inRange h [.object (.heap l), .scalar (.usize i), v2] = true at hRange
    simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, hCell, decide_eq_true_eq] at hRange
    have hIf : (if h : i.toNat < b.size then some (b.get i.toNat h) else none) =
        some (b.get i.toNat hRange) := by
      split
      · rfl
      · contradiction
    have hCore : ∃ c2, allLent q.params q.args = true ∧
        contents h q.args = some [.leaf (.byteArray b), .scalar (.usize i), c2] ∧
        (leafTable q.name).bind (fun f => f [.leaf (.byteArray b), .scalar (.usize i), c2]) =
          some (.scalar (.uint8 (b.get i.toNat hRange))) := by
      rcases hV2 with hE | ⟨k, hB, hE⟩
      · have hv2 : v2 = .erased := hE
        subst hv2
        refine ⟨.erased, by simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?],
          by simp [contents, hArgs, content, hCell, isLeaf], ?_⟩
        rw [hName]
        change fn3? (fun (b : ByteArray) (i : BitVec 32) (_ : Gone) =>
          if h : i.toNat < b.size then some (b.get i.toNat h) else none)
          [.leaf (.byteArray b), .scalar (.usize i), .erased] =
          some (.scalar (.uint8 (b.get i.toNat hRange)))
        simp only [fn3?, Leaf.read, Leaf.give, Bind.bind, Option.bind, pure]
        rw [hIf]
      · have hv2 : v2 = .object (.tagged k hB) := hE
        subst hv2
        refine ⟨.tagged k hB, by simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?],
          by simp [contents, hArgs, content, hCell, isLeaf], ?_⟩
        rw [hName]
        change fn3? (fun (b : ByteArray) (i : BitVec 32) (_ : Gone) =>
          if h : i.toNat < b.size then some (b.get i.toNat h) else none)
          [.leaf (.byteArray b), .scalar (.usize i), .tagged k hB] =
          some (.scalar (.uint8 (b.get i.toNat hRange)))
        simp only [fn3?, Leaf.read, Leaf.give, Bind.bind, Option.bind, pure]
        rw [hIf]
    obtain ⟨c2, hLent, hCont, hTab⟩ := hCore
    refine ⟨b.get i.toNat hRange, fun w => ?_⟩
    have hS : scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (b.get i.toNat hRange))) h w none := by
      change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
      unfold leafMeaning
      simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
        Spec.ScalarValue.type]
      rfl
    exact ⟨by rw [meaning_eq_scalar (by rw [hName]; rfl)]; exact hS, hS⟩

/-- Complete unconditional `Served` proof for `ByteArray.uget`. -/
theorem byteArrayUgetServed : Served tablePrimitives tableHost ByteArrayUgetTyped where
  total w prog t wf typed live _ :=
    let ⟨_, eq⟩ := byteArrayUget_answers prog t wf typed live
    ⟨_, _, (eq w).1⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live mem vals ok := by
    obtain ⟨b, eq⟩ := byteArrayUget_answers prog t wf typed live
    rw [(eq w).1] at ok
    cases ok
    refine .inr ⟨lane (.uint8 b), s, am, ?_, Nat.le_refl _, .refl _, mem, lane_rel (.uint8 b),
      Nat.le_refl _, Nat.le_add_right _ _⟩
    have hIo : (m.metaOf q.name).publicIO = false := by
      obtain ⟨_, d, attr, _, _, _, found, ext, quiet, _⟩ := t
      exact prog.priv q.name d found attr ext quiet
    rw [host_eq_scalar (by rw [t.1]; rfl) hIo]
    exact scalar_target hIo wf live mem.heap vals (eq w).2

/-- **Complete `HelperEntry` for `ByteArray.uget`** with zero argument conditions in `covers`. -/
noncomputable def byteArrayUgetEntry : HelperEntry tablePrimitives tableHost :=
  byteArrayUgetEntryOfServed byteArrayUgetServed

/-- **Combined joint-table entry** uniting `Fixed.entry` (fixed-width arithmetic/bitops),
`ArrayRead.entry` (`Array.{size, usize, ugetBorrowed, uget}`), `stringCmpEntry`
(`String.{compare, decEq, decidableLT}`), and `byteArrayUgetEntry` (`ByteArray.uget`) —
all with zero argument conditions in `covers`. -/
noncomputable def all : HelperEntry tablePrimitives tableHost :=
  (ArrayRead.withFixed.union stringCmpEntry (by
    intro t hLeft hRight
    obtain ⟨n, rfl, hStr⟩ := hRight
    change Fixed.entry.owns (.declaration n) ∨ ArrayRead.entry.owns (.declaration n) at hLeft
    rcases hLeft with hFix | hArr
    · change ∃ k, CallTarget.declaration n = CallTarget.declaration k ∧
        FirTalos.Binary.ExternalWords.SupportedWidth k at hFix
      obtain ⟨_, hEq, hSupp⟩ := hFix
      cases hEq
      have hMem := Array.contains_iff_mem.mp hSupp.1
      have hDisj : FirTalos.Binary.LinkerFixedWidth.allPureFixedWidthDecls.all
          (fun k => k != ``String.compare && k != ``String.decEq && k != ``String.decidableLT) = true := by
        decide +kernel
      have hRes := Array.all_eq_true_iff_forall_mem.mp hDisj n hMem
      rcases hStr with rfl | rfl | rfl <;> simp at hRes
    · change (((∃ k, CallTarget.declaration n = CallTarget.declaration k ∧ k = `Array.size) ∨
        (∃ k, CallTarget.declaration n = CallTarget.declaration k ∧ k = `Array.usize)) ∨
        (∃ k, CallTarget.declaration n = CallTarget.declaration k ∧ k = `Array.ugetBorrowed)) ∨
        CallTarget.declaration n = CallTarget.declaration `Array.uget at hArr
      rcases hArr with ((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | eq
      · cases eq; rcases hStr with h | h | h <;> exact absurd h (by decide)
      · cases eq; rcases hStr with h | h | h <;> exact absurd h (by decide)
      · cases eq; rcases hStr with h | h | h <;> exact absurd h (by decide)
      · cases eq; rcases hStr with h | h | h <;> exact absurd h (by decide))).union
  byteArrayUgetEntry (by
    intro t hLeft hRight
    obtain ⟨n, rfl, hBA⟩ := hRight
    change n = ``ByteArray.uget at hBA
    subst hBA
    change (Fixed.entry.owns (.declaration ``ByteArray.uget) ∨
        ArrayRead.entry.owns (.declaration ``ByteArray.uget)) ∨
      stringCmpEntry.owns (.declaration ``ByteArray.uget) at hLeft
    rcases hLeft with (hFix | hArr) | hStr
    · change ∃ k, CallTarget.declaration ``ByteArray.uget = CallTarget.declaration k ∧
        FirTalos.Binary.ExternalWords.SupportedWidth k at hFix
      obtain ⟨_, hEq, hSupp⟩ := hFix
      cases hEq
      have hMem := Array.contains_iff_mem.mp hSupp.1
      have hDisj : FirTalos.Binary.LinkerFixedWidth.allPureFixedWidthDecls.all
          (fun k => k != ``ByteArray.uget) = true := by decide +kernel
      have hRes := Array.all_eq_true_iff_forall_mem.mp hDisj ``ByteArray.uget hMem
      simp at hRes
    · change (((∃ k, CallTarget.declaration ``ByteArray.uget = CallTarget.declaration k ∧ k = `Array.size) ∨
        (∃ k, CallTarget.declaration ``ByteArray.uget = CallTarget.declaration k ∧ k = `Array.usize)) ∨
        (∃ k, CallTarget.declaration ``ByteArray.uget = CallTarget.declaration k ∧ k = `Array.ugetBorrowed)) ∨
        CallTarget.declaration ``ByteArray.uget = CallTarget.declaration `Array.uget at hArr
      rcases hArr with ((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | eq <;>
        exact absurd (CallTarget.declaration.inj eq) (by decide)
    · obtain ⟨_, eq, hS⟩ := hStr
      cases eq
      rcases hS with h | h | h <;> exact absurd h (by decide))

end FirTalos.Linking.Joint.StringRead
