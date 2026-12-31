import Batteries.Tactic.OpenPrivate
import Fir.Compiler.ReleasedHost
import FirTalos.Binary.JointFixedWidthNat
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointStringPosRaw
import FirTalos.Binary.LinkerIntArith
import FirTalos.Binary.LinkerLiteral
import FirTalos.Binary.LinkerNatAddSubAlloc
import FirTalos.Binary.RuntimeOperations

/-!
# Allocating `String.Pos.Raw` primitives as joint table entries over `tableHostIn`

Provides complete unconditional `HelperEntry tablePrimitives tableHostIn` entries (zero argument
conditions in `covers`, deriving `NaturalValidatorAdmission` unconditionally from `MemRel true`
via `Numbers.natural_admission`) for the allocating `String.Pos.Raw` primitives that match
`tableHostIn` (`Fir/Compiler/ReleasedHost.lean`), plus mechanized witnesses for the two ops
whose emitted Wasm does not preserve `tableHostIn`'s exact `StoreView`/`Mirrors` boundary:

1. **`nextEntry` (`String.Pos.Raw.next`)** and **`prevEntry` (`String.Pos.Raw.prev`)**:
   - Complete unconditional `HelperEntry tablePrimitives tableHostIn` across ALL canonical `Nat`
     positions (immediate `≤ 2^31 - 1`, 1-limb `[2^31, 2^64 - 1]`, and arbitrary multi-limb
     `≥ 2^64`), covering free-list reuse, bump allocation (with/without page growth), and marked
     OOM in BOTH observing and bounded runs (`Mode`).
   - Combined into `entry : HelperEntry tablePrimitives tableHostIn` and united with
     `readReleased` (`JointStringPosRaw.entry.released`) into
     `withStringPosRawRead : HelperEntry tablePrimitives tableHostIn` (covering 4/5
     `String.Pos.Raw.*` ops in one joint table entry).
2. **`String.Pos.Raw.extract`**:
   - Complete host side (`served_extract : Served tablePrimitives tableHostIn ExtractTyped`) and
     complete full-group linker installation (`extractInstalled`), PLUS positive reuse-padding
     equality witness `extract_reuse_padding_clean` confirming that `ResidentString.extractFunction`'s
     `zeroTailWord8` step zeroes all trailing alignment-padding bytes `[32 + outLen .. align8 (32 + outLen))`
     on a dirty reused free-list block (matching `allocateIn (allocateString · out)`).
     (Full `extractEntry : HelperEntry tablePrimitives tableHostIn` is assembled in
     `JointStringPosRawExtract.lean`.)
3. **`ByteArray.emptyWithCapacity`**:
   - Mechanized witness `byteArrayEmptyWithCapacity_tableHostIn_mismatch` proving that
     `tableHostIn` (`leafHostIn`) ignores requested capacity `c` (always allocating 32 bytes with
     `aux2 = 0`), whereas `ResidentByteArray.emptyWithCapacityFunction` allocates `align8 (32 + c)`
     bytes with `aux2 = c` (and traps OOM at `c = UInt32.size - 39`), matching
     `bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md`.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.StringPosRawAlloc

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.StringPosRawContract
open FirTalos.Binary.LinkerNatArith (NaturalRep CanonicalNaturalHeap NatCoreInstalled)
open FirTalos.Binary.LinkerNatAddSubAlloc (NatBigCoreInstalled NatAddInstalled NatSubInstalled
  NatOpOutcome LiveNaturalBlock liveNaturalBlock_of_specValueRel
  natAdd_allocating_refines natSub_allocating_refines
  allocateOneLimb_adapt_of_same naturalSum_adapt_of_same bigAllocate_adapt_of_same
  magnitudeCount_adapt_of_same makeNatural_adapt_of_same naturalCount_adapt_of_same)
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.CoreHelperStays (allocateFunction_settled)
open FirTalos.Resident.Reuse FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.StringPosRaw
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.BinaryNames (prepare)
open private applyStep applySteps applyStepsPlanned checkPostconditions transform isTailCallStep
  helperTailCalls applyPersistentPlan
  from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private boundOk from FirTalos.HostedAdapterCoverage
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private HasExtImport hasExtImport_of_runtime_filter hasExtImport_of_decl_filter
  same_eq_of_locals_eq exact_of_same_limb exact_of_same_magnitudeLimb
  exact_of_same_compareAt exact_of_same_compare helperEntry_of_adapt
  from FirTalos.Binary.NatDecisionContract
open FirTalos.Linking.FixedWidthNat (HasNames)
open FirTalos.Linker (persistentPlan probeModule)
open private plan_hasNames_of_old hasNames_of_has hasNames_of_names has_of_stay
  tailCall_rewriteFunction_name from FirTalos.Binary.FixedWidthNatContract
open private array_to_two allLent_of_borrow content_of_admits_string content_of_admits_nat
  applyPersistentPlan_extImport_iff hasExtImport_of_installFunctions hasExtImport_of_front
  policy_mem_steps posRawHelper_rooted bigPosAllHelpers_real callee_mem_of_valid
  from FirTalos.Binary.JointStringPosRaw
open private calls_of_declCalls declCalls hasRuntimeCall residentBigNumeric_extName_eq
  from FirTalos.Binary.LinkerNatArith
open private free_of_name still_of_noGlobals from FirTalos.Binary.LinkerStringPosRaw
open private tw_mono wp_loadPositionParts bigNatExtName_add bigNatExtName_sub
  decoded_helper_of_kept kept_has_member decodePhysicalLanes_two_i32
  unpack_string_and_canonical_pos callSignature?_of_closed_same
  from FirTalos.Binary.StringPosRawContract
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private makeNatural_helperStore_outcome alloc_post_rel typed_answerIn_observe_none
  from FirTalos.Binary.JointFixedWidthNat
open private writeHeader32_rel_eq from FirTalos.Binary.LinkerLiteral
open private checkLoadPhysical checkStorePhysical from Fir.Wasm.Validate

/-! ## Section 1: Source signatures, `Served tablePrimitives tableHostIn`, and mismatch witnesses -/

/-- Source declaration signature for `String.Pos.Raw.next` (borrowing both parameters). -/
def NextTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``String.Pos.Raw.next ∧
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧
    ImpureType.ofExpr? d.type = some .tobject

/-- Source declaration signature for `String.Pos.Raw.prev` (borrowing both parameters). -/
def PrevTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``String.Pos.Raw.prev ∧
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧
    ImpureType.ofExpr? d.type = some .tobject

/-- Source declaration signature for `String.Pos.Raw.extract` (borrowing all three parameters). -/
def ExtractTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``String.Pos.Raw.extract ∧
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
      [some .object, some .tobject, some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧
    ImpureType.ofExpr? d.type = some .object

theorem NextTyped.toAllocTyped {m : Spec.Module} {n : Name} (h : NextTyped m n) :
    Joint.StringPosRaw.AllocTyped m n := by
  refine ⟨.inl h.1, fun d found attr ext => ?_⟩
  obtain ⟨hNotP, hPs, _, hRes⟩ := h.2 d found attr ext
  have hNe : n ≠ ``String.Pos.Raw.extract := by rw [h.1]; decide
  simp [hNe, hNotP, hPs, hRes]

theorem PrevTyped.toAllocTyped {m : Spec.Module} {n : Name} (h : PrevTyped m n) :
    Joint.StringPosRaw.AllocTyped m n := by
  refine ⟨.inr (.inl h.1), fun d found attr ext => ?_⟩
  obtain ⟨hNotP, hPs, _, hRes⟩ := h.2 d found attr ext
  have hNe : n ≠ ``String.Pos.Raw.extract := by rw [h.1]; decide
  simp [hNe, hNotP, hPs, hRes]

theorem ExtractTyped.toAllocTyped {m : Spec.Module} {n : Name} (h : ExtractTyped m n) :
    Joint.StringPosRaw.AllocTyped m n := by
  refine ⟨.inr (.inr h.1), fun d found attr ext => ?_⟩
  obtain ⟨hNotP, hPs, _, hRes⟩ := h.2 d found attr ext
  exact ⟨hNotP, by simp [h.1, hPs, hRes]⟩

private theorem array_to_three {α : Type} {a : Array α} (h : a.size = 3) :
    ∃ x y z, a = #[x, y, z] := by
  rcases a with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x l1 =>
    cases l1 with
    | nil => simp at h
    | cons y l2 =>
      cases l2 with
      | nil => simp at h
      | cons z l3 =>
        cases l3 with
        | nil => exact ⟨x, y, z, rfl⟩
        | cons _ _ => simp at h

private theorem leafGive_rawPos_matches_tobject (h : Spec.Heap .bits32) (p : String.Pos.Raw) :
    (build h (Leaf.give p)).2.matchesType .tobject = true := by
  unfold Leaf.give instLeafRaw instLeafNat
  dsimp only
  split <;> rfl

private theorem leafGive_rawPos_answerable (p : String.Pos.Raw) :
    answerable (Leaf.give p) = true := by
  unfold Leaf.give instLeafRaw instLeafNat
  dsimp only
  split
  · rfl
  · next hNot => simp only [answerable, decide_eq_true_eq]; omega

private theorem answers_next_prev {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : NextTyped m q.name ∨ PrevTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (w : Nat) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  have hPub : q.publicIO = false := (request_private p wf fun d found attr ext =>
    t.elim (fun t => (t.2 d found attr ext).1) (fun t => (t.2 d found attr ext).1)).2
  obtain ⟨_, d, found, ext, params, result, _, mode, _, bound⟩ := wf
  have hDecl :
      (q.name = ``String.Pos.Raw.next ∨ q.name = ``String.Pos.Raw.prev) ∧
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject] ∧
      d.params.toList.all (·.borrow) = true ∧
      ImpureType.ofExpr? d.type = some .tobject := by
    rcases t with ⟨hN, hD⟩ | ⟨hN, hD⟩
    · obtain ⟨_, b, c, e⟩ := hD d found _ ext; exact ⟨.inl hN, b, c, e⟩
    · obtain ⟨_, b, c, e⟩ := hD d found _ ext; exact ⟨.inr hN, b, c, e⟩
  obtain ⟨hName, hParamTypes, hBorrow, hResType⟩ := hDecl
  have hSz : q.args.size = 2 := by
    have hLen := congrArg List.length hParamTypes
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using hLen
  obtain ⟨a0, a1, hArgs⟩ := array_to_two hSz
  have hArgTypes : Spec.argTypes .bits32 q.name = some [.string, .nat] := by
    rcases hName with hEq | hEq <;> rw [hEq] <;> rfl
  simp only [Spec.Request.typed, hPub, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, Bool.and_true] at typed
  have hAd0 : Spec.ArgType.string.admits h a0 = true := by simpa using typed.1.1.2.1
  have hAd1 : Spec.ArgType.nat.admits h a1 = true := by simpa using typed.1.1.2.2
  obtain ⟨s, hC0⟩ := content_of_admits_string hAd0 fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c2, n, hC1, hReadN⟩ := content_of_admits_nat hAd1 fun l hp => live l (.root (by simp [hArgs]) hp)
  have hContents : contents h q.args = some [.leaf (.string s), c2] := by
    simp [contents, hArgs, hC0, hC1]
  have hAllLent : allLent q.params q.args = true := by
    rw [params]; exact allLent_of_borrow hBorrow
  have hOwned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start p.accepted).1).mode found]
    rcases hName with hEq | hEq <;> rw [hEq] <;> rfl
  have hRes : q.result = .tobject := Option.some.inj (result.symm.trans hResType)
  have hReadP : Leaf.read (α := String.Pos.Raw) c2 = some ⟨n⟩ := by
    change (Leaf.read (α := Nat) c2).map String.Pos.Raw.mk = some ⟨n⟩
    rw [hReadN]; rfl
  rcases hName with hNext | hPrev
  · let out := String.Pos.Raw.next s ⟨n⟩
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s), c2]) = some (Leaf.give out) := by
      rw [hNext]
      simp [leafTable, natTable, intTable, byteTable, word32Table, word64Table, usizeTable,
        stringTable, fn2, fn2?, hReadP, out]; rfl
    refine ⟨(build h (Leaf.give out)).2, (build h (Leaf.give out)).1, ?_⟩
    simp only [tablePrimitives, Contract.Primitives.select, hNext,
      show isArrayRead ``String.Pos.Raw.next = false from rfl, Bool.false_eq_true, ↓reduceIte]
    change leafMeaning (fun args => (leafTable q.name).bind (fun f => f args)) q h w = _
    unfold leafMeaning
    rw [hAllLent, hOwned, hContents]
    simp only [Option.bind_some, hTab, leafGive_rawPos_answerable, hRes,
      leafGive_rawPos_matches_tobject, Bool.true_and, ↓reduceIte]
    rfl
  · let out := String.Pos.Raw.prev s ⟨n⟩
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s), c2]) = some (Leaf.give out) := by
      rw [hPrev]
      simp [leafTable, natTable, intTable, byteTable, word32Table, word64Table, usizeTable,
        stringTable, fn2, fn2?, hReadP, out]; rfl
    refine ⟨(build h (Leaf.give out)).2, (build h (Leaf.give out)).1, ?_⟩
    simp only [tablePrimitives, Contract.Primitives.select, hPrev,
      show isArrayRead ``String.Pos.Raw.prev = false from rfl, Bool.false_eq_true, ↓reduceIte]
    change leafMeaning (fun args => (leafTable q.name).bind (fun f => f args)) q h w = _
    unfold leafMeaning
    rw [hAllLent, hOwned, hContents]
    simp only [Option.bind_some, hTab, leafGive_rawPos_answerable, hRes,
      leafGive_rawPos_matches_tobject, Bool.true_and, ↓reduceIte]
    rfl

private theorem answers_extract {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : ExtractTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (w : Nat) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  have hPub : q.publicIO = false := (request_private p wf fun d found attr ext => (t.2 d found attr ext).1).2
  obtain ⟨_, d, found, ext, params, result, _, mode, _, bound⟩ := wf
  obtain ⟨hName, hDecl⟩ := t
  obtain ⟨_, hParamTypes, hBorrow, hResType⟩ := hDecl d found _ ext
  have hSz : q.args.size = 3 := by
    have hLen := congrArg List.length hParamTypes
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using hLen
  obtain ⟨a0, a1, a2, hArgs⟩ := array_to_three hSz
  have hArgTypes : Spec.argTypes .bits32 q.name = some [.string, .nat, .nat] := by
    rw [hName]; rfl
  simp only [Spec.Request.typed, hPub, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, Bool.and_true] at typed
  have hAd0 : Spec.ArgType.string.admits h a0 = true := by simpa using typed.1.1.2.1
  have hAd1 : Spec.ArgType.nat.admits h a1 = true := by simpa using typed.1.1.2.2.1
  have hAd2 : Spec.ArgType.nat.admits h a2 = true := by simpa using typed.1.1.2.2.2
  obtain ⟨s, hC0⟩ := content_of_admits_string hAd0 fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c1, n1, hC1, hReadN1⟩ := content_of_admits_nat hAd1 fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c2, n2, hC2, hReadN2⟩ := content_of_admits_nat hAd2 fun l hp => live l (.root (by simp [hArgs]) hp)
  have hContents : contents h q.args = some [.leaf (.string s), c1, c2] := by
    simp [contents, hArgs, hC0, hC1, hC2]
  have hAllLent : allLent q.params q.args = true := by
    rw [params]; exact allLent_of_borrow hBorrow
  have hOwned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start p.accepted).1).mode found, hName]; rfl
  have hRes : q.result = .object := Option.some.inj (result.symm.trans hResType)
  have hReadP1 : Leaf.read (α := String.Pos.Raw) c1 = some ⟨n1⟩ := by
    change (Leaf.read (α := Nat) c1).map String.Pos.Raw.mk = some ⟨n1⟩
    rw [hReadN1]; rfl
  have hReadP2 : Leaf.read (α := String.Pos.Raw) c2 = some ⟨n2⟩ := by
    change (Leaf.read (α := Nat) c2).map String.Pos.Raw.mk = some ⟨n2⟩
    rw [hReadN2]; rfl
  let out := String.Pos.Raw.extract s ⟨n1⟩ ⟨n2⟩
  have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s), c1, c2]) =
      some (.leaf (.string out)) := by
    rw [hName]
    simp [leafTable, natTable, intTable, byteTable, word32Table, word64Table, usizeTable,
      stringTable, fn3, fn3?, hReadP1, hReadP2, Leaf.give, out]; rfl
  refine ⟨(build h (.leaf (.string out))).2, (build h (.leaf (.string out))).1, ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, hName,
    show isArrayRead ``String.Pos.Raw.extract = false from rfl, Bool.false_eq_true, ↓reduceIte]
  change leafMeaning (fun args => (leafTable q.name).bind (fun f => f args)) q h w = _
  unfold leafMeaning
  rw [hAllLent, hOwned, hContents]
  simp only [Option.bind_some, hTab, answerable, hRes, build, Spec.alloc,
    Spec.Value.matchesType, Bool.true_and]
  rfl

/-- Host side (`Served tablePrimitives tableHostIn`) for `String.Pos.Raw.next`. -/
theorem served_next : Served tablePrimitives tableHostIn NextTyped :=
  .released fun w p t wf typed live _ => answers_next_prev p (.inl t) wf typed live w

/-- Host side (`Served tablePrimitives tableHostIn`) for `String.Pos.Raw.prev`. -/
theorem served_prev : Served tablePrimitives tableHostIn PrevTyped :=
  .released fun w p t wf typed live _ => answers_next_prev p (.inr t) wf typed live w

/-- Host side (`Served tablePrimitives tableHostIn`) for `String.Pos.Raw.extract`. -/
theorem served_extract : Served tablePrimitives tableHostIn ExtractTyped :=
  .released fun w p t wf typed live _ => answers_extract p t wf typed live w

/-- `JointStringPosRaw.entry` (`String.Pos.Raw.{get, isValid}`) lifted to `tableHostIn` via
`HelperEntry.released`. -/
noncomputable def readReleased : HelperEntry tablePrimitives tableHostIn :=
  Joint.StringPosRaw.entry.released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) fun w p ⟨_, eq, t⟩ wf typed live => by
    cases eq
    obtain ⟨x, ok, _⟩ := Joint.StringPosRaw.answers p t wf typed live w
    exact .inr ⟨.scalar x, ok⟩

/-! ### Mechanized mismatch witnesses (`ByteArray.emptyWithCapacity` and `String.Pos.Raw.extract` reuse padding) -/

/-- **Mechanized mismatch witness for `ByteArray.emptyWithCapacity` against `tableHostIn`:**
`tableHostIn` (`leafHostIn` + `answerIn`) ignores the requested capacity `c` of
`ByteArray.emptyWithCapacity c` and ALWAYS allocates a 32-byte `ByteArray.empty` block
(`allocationBytes = 32`, `aux2 = 0`), whereas `ResidentByteArray.emptyWithCapacityFunction`
allocates `align8 (32 + c)` bytes (`aux2 = c`) and traps with OOM whenever
`c > UInt32.size - 40` (cf. `bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md`).

Specifically, on `MemoryState.initial`:
1. At `c = 1`, `answerIn MemoryState.initial 0 (Leaf.give (ByteArray.emptyWithCapacity 1))`
   succeeds with `heapCursor = heapBase + 32` (`96`), whereas the Wasm helper allocates
   `align8 (headerBytes + 1) = 40` bytes (`heapBase + 40 = 104 ≠ 96`) and writes `aux2 = 1 ≠ 0`.
2. At `c = UInt32.size - 39`, `tableHostIn`'s `answerIn` still succeeds in 32 bytes, whereas
   `ResidentByteArray.allocateFunction` hits its capacity overflow OOM guard
   (`UInt32.size - (headerBytes + target.heapAlignment) < c`). -/
theorem byteArrayEmptyWithCapacity_tableHostIn_mismatch :
    (∃ t a,
      answerIn MemoryState.initial 0 (Leaf.give (ByteArray.emptyWithCapacity 1)) = .ok (.word32 a) t 0 none ∧
      t.heapCursor = heapBase + 32 ∧
      align8 (headerBytes + 1) = 40 ∧
      t.heapCursor ≠ heapBase + align8 (headerBytes + 1)) ∧
    (∃ t a,
      answerIn MemoryState.initial 0 (Leaf.give (ByteArray.emptyWithCapacity (UInt32.size - 39))) =
        .ok (.word32 a) t 0 none ∧
      UInt32.size - (headerBytes + target.heapAlignment) < UInt32.size - 39) := by
  have hEmpty1 : ByteArray.emptyWithCapacity 1 = ByteArray.empty := rfl
  have hEmptyBig : ByteArray.emptyWithCapacity (UInt32.size - 39) = ByteArray.empty := rfl
  have hInitHeap : HeapRel { dispatch := {}, descriptors := {}, shapes := [] } #[] MemoryState.initial AddrMap.empty := {
    frontier := MemoryState.initial_frontierInvariant
    cursorPos := by simp [MemoryState.initial, heapBase]
    domainBound := fun _ _ h => by simp [AddrMap.empty] at h
    live := fun _ _ h => by simp at h
    disjoint := fun _ _ _ _ _ _ _ _ _ h => by simp at h }
  have hRoom : cellBytes (.byteArray ByteArray.empty) ≤ wordModulus - MemoryState.initial.heapCursor := by
    simp [cellBytes, payloadBytes, containerExtent, MemoryState.initial, heapBase, headerBytes, align8,
      wordModulus]
  obtain ⟨t, a, hAlloc⟩ := allocateLeaf_enough hInitHeap (o := .byteArray ByteArray.empty) rfl hRoom
  have hCur : t.heapCursor = heapBase + 32 := by
    have hPl := allocateLeaf_placed hInitHeap (o := .byteArray ByteArray.empty) rfl hAlloc
    have hSp := hPl.spent
    simp only [MemoryState.initial, cellBytes, payloadBytes, headerBytes, align8] at hSp
    simpa [ByteArray.size, containerExtent] using hSp
  have hAns : answerIn MemoryState.initial 0 (.leaf (.byteArray ByteArray.empty)) =
      .ok (.word32 a) { t with released := [] } 0 none := by
    unfold answerIn Primitives.place allocateIn
    dsimp only
    rw [hAlloc]
    simp [MemoryState.initial, ReleasedBlockIndex.takeExact, Except.map]
  refine ⟨⟨{ t with released := [] }, a, ?_, hCur, by decide, by rw [hCur]; decide⟩,
          ⟨{ t with released := [] }, a, ?_, by decide⟩⟩
  · simpa [hEmpty1, Leaf.give] using hAns
  · simpa [hEmptyBig, Leaf.give] using hAns

/-- Positive reuse-padding equality witness for `String.Pos.Raw.extract`: on a dirty
40-byte released block with stale byte `65` at offset `36`, `ResidentString.extractFunction`'s
`zeroTailWord8` + `copyMemBytes` sequence zeroes all trailing alignment-padding bytes
`[33..39]`, matching `allocateIn (allocateString · "h")` byte-for-byte! -/
theorem extract_reuse_padding_clean :
    let out := String.Pos.Raw.extract "hello" ⟨0⟩ ⟨1⟩
    let blk : ReleasedBlock := ⟨⟨heapBase, by decide⟩, 40⟩
    let s0 : MemoryState :=
      { memory := MemoryState.initial.memory.set! (heapBase + 36) 65
        heapCursor := heapBase + 40
        released := [blk] }
    let wMem0 : Wasm.Mem :=
      { pages := 1, bytes := fun x => if x = heapBase + 36 then 65 else 0 }
    let wMemAfter :=
      copyMemBytes
        (zeroTailWord8
          (writeHeader32Aux2 wMem0 (UInt32.ofNat heapBase) ObjectKind.string.code
            stringUtf8Marker 1 0 40)
          (UInt32.ofNat heapBase) 1)
        (UInt32.ofNat headerBytes + UInt32.ofNat heapBase)
        (fun _ => 104) 1
    out = "h" ∧
    (∃ s1, allocateIn (allocateString · out) [blk] s0 = .ok (s1, [], blk.address) ∧
      s1.memory[heapBase + 36]? = some 0) ∧
    wMemAfter.bytes (heapBase + 36) = 0 ∧
    (some (wMemAfter.bytes (heapBase + 36)) = some (0 : UInt8)) := by
  dsimp only
  have hOut : String.Pos.Raw.extract "hello" ⟨0⟩ ⟨1⟩ = "h" := by decide
  refine ⟨hOut, ?_, ?_, ?_⟩
  · rw [hOut]
    have hSpec := stringLiteral_objectWriteSpec (value := "h") (by decide) (by decide)
    obtain ⟨t, hAlloc, hCurT, _, hSzT, _, _, hRelT⟩ :=
      hSpec.alloc_ok MemoryState.initial MemoryState.initial_frontierInvariant
        (by simp [MemoryState.initial])
        (by simp [MemoryState.initial, heapBase, headerBytes, align8, stringUtf8Bytes]; decide)
    have hBytesLen : (stringUtf8Bytes "h").length = 1 := by decide
    have hAlign40 : align8 (headerBytes + (stringUtf8Bytes "h").length) = 40 := by rw [hBytesLen]; decide
    rw [hAlign40] at hCurT hSzT
    have hDiff : t.heapCursor - MemoryState.initial.heapCursor = 40 := by rw [hCurT]; omega
    let blk : ReleasedBlock := ⟨⟨heapBase, by decide⟩, 40⟩
    let s0 : MemoryState :=
      { memory := MemoryState.initial.memory.set! (heapBase + 36) 65
        heapCursor := heapBase + 40
        released := [blk] }
    have hAlIn : allocateIn (allocateString · "h") [blk] s0 =
        .ok (s0.moveTo t ⟨heapBase, by decide⟩ blk, [], blk.address) := by
      unfold allocateIn; dsimp only
      rw [hAlloc]; dsimp only; rw [hDiff]
      simp [ReleasedBlockIndex.takeExact, blk]; rfl
    have hGrowInit : MemoryState.initial.memory.growToFit (MemoryState.initial.heapCursor + 40) =
        MemoryState.initial.memory := by
      simp [LinearMemory.growToFit, MemoryState.initial, LinearMemory.withPages, heapBase, wasmPageBytes]
    have hTSz : t.memory.size = wasmPageBytes := by
      rw [hSzT, hGrowInit]; simp [MemoryState.initial, LinearMemory.withPages]
    have hMem0Rel : ResidentMemoryRel
        { MemoryState.initial with memory := MemoryState.initial.memory.growToFit (MemoryState.initial.heapCursor + 40) }
        { pages := 1, bytes := fun _ => 0 } := by
      rw [hGrowInit]
      refine ⟨by simp [MemoryState.initial, LinearMemory.withPages],
        by simp only [MemoryState.initial, LinearMemory.withPages, Array.size_replicate, Nat.one_mul, wasmPageBytes]; decide,
        fun idx hIdx => ?_⟩
      simp [MemoryState.initial, LinearMemory.withPages]
    have hTRel := hRelT { pages := 1, bytes := fun _ => 0 } hMem0Rel
    have hTByte : t.memory[heapBase + 36]? = some 0 := by
      have hLtT : heapBase + 36 < t.memory.size := by rw [hTSz]; unfold heapBase wasmPageBytes; omega
      rw [Array.getElem?_eq_getElem hLtT, ← hTRel.byte_eq (heapBase + 36) hLtT]
      have hWr0 : (writeStringBytesWasm { pages := 1, bytes := fun _ => 0 }
          (UInt32.ofNat MemoryState.initial.heapCursor) "h").bytes (heapBase + 36) = 0 := by
        unfold writeStringBytesWasm; dsimp only
        have hCur64 : (UInt32.ofNat MemoryState.initial.heapCursor).toNat = heapBase := by
          simp [MemoryState.initial, heapBase]
        rw [writeBytesWasm_outside _ (by rw [hCur64, hBytesLen]; unfold heapBase headerBytes UInt32.size; omega)
              (by rw [hCur64, hBytesLen]; unfold heapBase headerBytes; omega),
            writeHeader32_outside _ (by rw [hCur64]; unfold heapBase headerBytes UInt32.size; omega)
              (by rw [hCur64]; unfold heapBase headerBytes; omega),
            zeroMemWords_inside _ (by rw [hCur64, hBytesLen]; unfold heapBase headerBytes align8 UInt32.size; omega)
              (by rw [hCur64]; omega)
              (by rw [hCur64, hBytesLen]; unfold heapBase headerBytes align8; omega)]
      exact congrArg some hWr0
    refine ⟨s0.moveTo t ⟨heapBase, by decide⟩ blk, hAlIn, ?_⟩
    have hExtSz : (t.memory.extract heapBase (heapBase + 40)).size = 40 := by
      rw [Array.size_extract, hTSz]; unfold heapBase wasmPageBytes; omega
    have hExtAt : (t.memory.extract heapBase (heapBase + 40))[36]? = some 0 := by
      rw [Array.getElem?_extract, Nat.min_eq_left (by rw [hTSz]; unfold heapBase wasmPageBytes; omega)]
      simp only [show 36 < heapBase + 40 - heapBase by omega, ↓reduceIte]
      exact hTByte
    have hInitSz : MemoryState.initial.memory.size = wasmPageBytes := by
      change (LinearMemory.withPages 1).size = wasmPageBytes
      rw [LinearMemory.withPages, Array.size_replicate, Nat.one_mul]
    have hS0Sz : s0.memory.size = wasmPageBytes := by
      dsimp only [s0]; rw [Array.size_set!, hInitSz]
    unfold MemoryState.moveTo
    dsimp only [blk]
    generalize s0.memory = sm0 at hS0Sz ⊢
    rw [LinearMemory.paste_byte sm0 _ (by rw [hExtSz]; omega) (by rw [hS0Sz]; unfold heapBase wasmPageBytes; omega)]
    exact hExtAt
  · have hAdd : (UInt32.ofNat headerBytes + UInt32.ofNat heapBase).toNat = heapBase + headerBytes := by
      decide
    rw [copyMemBytes_outside _ (by rw [hAdd]; unfold heapBase headerBytes UInt32.size; omega)
      (by rw [hAdd]; unfold heapBase headerBytes; omega)]
    exact zeroTailWord8_inside (by decide) (by decide) (by decide) (by decide)
  · have hAdd : (UInt32.ofNat headerBytes + UInt32.ofNat heapBase).toNat = heapBase + headerBytes := by
      decide
    rw [copyMemBytes_outside _ (by rw [hAdd]; unfold heapBase headerBytes UInt32.size; omega)
      (by rw [hAdd]; unfold heapBase headerBytes; omega)]
    rw [zeroTailWord8_inside (by decide) (by decide) (by decide) (by decide)]

/-! ## Section 2: Full transitive closed helper groups & `HelperInstalled` -/

section LinkerSide

/-- The 5 `ResidentNumeric` internal helpers needed across `String.Pos.Raw.{next, prev, extract}`. -/
def posRawAllocNumHelpers : List FwFunction := [
  ResidentNumeric.allocateOneLimbFunction,
  ResidentNumeric.naturalLowFunction,
  ResidentNumeric.naturalHighFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.naturalSumFunction]

/-- The 19 `ResidentBigNumeric` helpers (internal + `natAdd` + `natSub`) needed across
`String.Pos.Raw.{next, prev, extract}`. -/
def posRawAllocBigHelpers : List FwFunction := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.integerCountFunction,
  ResidentBigNumeric.integerLowFunction,
  ResidentBigNumeric.integerHighFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentBigNumeric.compareAtFunction,
  ResidentBigNumeric.compareFunction,
  ResidentBigNumeric.sumCarryFromFunction,
  ResidentBigNumeric.writeSumFromFunction,
  ResidentBigNumeric.differenceScanFromFunction,
  ResidentBigNumeric.writeDifferenceFromFunction,
  ResidentBigNumeric.differenceLowFunction,
  ResidentBigNumeric.differenceHighFunction,
  ResidentBigNumeric.natAddFunction,
  ResidentBigNumeric.natSubFunction]

/-- String-side helpers for `String.Pos.Raw.next` (head = `rawNextFunction`). -/
def nextStrDeps : List FwFunction := [
  ResidentString.rawNextFunction,
  ResidentString.nextFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.utf8WidthFunction,
  ResidentString.makeNatural32Function]

/-- String-side helpers for `String.Pos.Raw.prev` (head = `rawPrevFunction`). -/
def prevStrDeps : List FwFunction := [
  ResidentString.rawPrevFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.isBoundaryFunction,
  ResidentString.makeNatural32Function]

/-- String-side helpers for `String.Pos.Raw.extract` (head = `rawExtractFunction`). -/
def extractStrDeps : List FwFunction := [
  ResidentString.rawExtractFunction,
  ResidentString.extractFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.isBoundaryFunction,
  ResidentString.allocateCapacityFunction,
  ResidentString.allocateFunction,
  ResidentString.copyBytesFunction]

/-- Complete allocator-free helper group for each allocating `String.Pos.Raw` op
(`head = posRawHelper d`). Every callee stays inside
`ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g :: posRawAllocGroup d`. -/
def posRawAllocGroup (d : Name) : List FwFunction :=
  (if d = ``String.Pos.Raw.next then nextStrDeps
   else if d = ``String.Pos.Raw.prev then prevStrDeps
   else extractStrDeps) ++ posRawAllocBigHelpers ++ posRawAllocNumHelpers

theorem posRawAllocGroup_head {d : Name} (h : IsPosRawAllocDecl d) :
    (posRawAllocGroup d).head? = some (posRawHelper d) := by
  rcases h with rfl | rfl | rfl
  · have h1 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.isValid := by decide
    simp [posRawAllocGroup, nextStrDeps, posRawHelper, h1, h2]
  · have h1 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.next := by decide
    simp [posRawAllocGroup, prevStrDeps, posRawHelper, h1, h2, h3]
  · have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
    have h4 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
    simp [posRawAllocGroup, extractStrDeps, posRawHelper, h1, h2, h3, h4]

private theorem bigExtName_natAdd_eq :
    ResidentBigNumeric.externalName `Nat.add = `fir_big_ext_Nat_add :=
  residentBigNumeric_extName_eq "Nat" "add" "Nat_add"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem bigExtName_natSub_eq :
    ResidentBigNumeric.externalName `Nat.sub = `fir_big_ext_Nat_sub :=
  residentBigNumeric_extName_eq "Nat" "sub" "Nat_sub"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

open private isHelper_of_simple from FirTalos.Binary.LinkerNatArith
open private noSelfTail_of_callsNe from FirTalos.Binary.JointStringPosRaw

/-- Reusable property bundle for every function in our allocating helper groups. -/
private structure HelperProps (f : FwFunction) : Prop where
  free : Linker.Free f.name
  still : Still f.body
  settled : Settled f
  isHelper : isHelper f.name = true
  nonempty : f.body ≠ []

private theorem helperProps_of_readInv {f : FwFunction} (h : LinkerStringRead.ReadHelperInvariants f) :
    HelperProps f :=
  ⟨h.free, h.still, h.settled, h.helper, h.real⟩

private theorem helperProps_of_noCall_or_helpers {f : FwFunction}
    (hFree : Linker.Free f.name) (hStill : Still f.body) (hHelper : isHelper f.name = true)
    (hNe : f.body ≠ []) (hNoRt : hasRuntimeCall f.body = false)
    (hCallees : ∀ n ∈ declCalls f.body, isHelper n = true ∧ n ≠ f.name) :
    HelperProps f :=
  ⟨hFree, hStill,
    ⟨hFree.1, calls_of_declCalls f.body hNoRt fun n hn => (hCallees n hn).1,
     noSelfTail_of_callsNe f.body (calls_of_declCalls f.body hNoRt fun n hn => (hCallees n hn).2)⟩,
    hHelper, hNe⟩

private theorem strHelper_props_of_readGroup {f : FwFunction} (hf : f ∈ stringPosRawReadGroup) :
    HelperProps f :=
  ⟨stringPosRawReadGroup_free f hf, stringPosRawReadGroup_still f hf,
   (stringPosRawReadGroup_group f hf).1, stringPosRawReadGroup_isHelper f hf,
   stringPosRawReadGroup_nonempty f hf⟩

private theorem posRawAllocNumHelpers_props :
    ∀ f ∈ posRawAllocNumHelpers, HelperProps f := by
  intro f hf
  simp only [posRawAllocNumHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact helperProps_of_readInv LinkerNatArith.allocateOneLimb_invariants
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact helperProps_of_readInv LinkerNatArith.makeNatural_invariants
  · exact helperProps_of_readInv LinkerNatArith.naturalSum_invariants

private theorem bigIntegerCount_props : HelperProps ResidentBigNumeric.integerCountFunction :=
  helperProps_of_noCall_or_helpers
    (free_of_name _ "fir_big_numeric_integer_count" rfl (by decide) (by decide) (by decide))
    (still_of_noGlobals _ (by decide +kernel))
    (isHelper_of_simple "fir_big_numeric_integer_count" (by decide) (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem bigIntegerLow_props : HelperProps ResidentBigNumeric.integerLowFunction :=
  helperProps_of_noCall_or_helpers
    (free_of_name _ "fir_big_numeric_integer_low" rfl (by decide) (by decide) (by decide))
    (still_of_noGlobals _ (by decide +kernel))
    (isHelper_of_simple "fir_big_numeric_integer_low" (by decide) (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem bigIntegerHigh_props : HelperProps ResidentBigNumeric.integerHighFunction :=
  helperProps_of_noCall_or_helpers
    (free_of_name _ "fir_big_numeric_integer_high" rfl (by decide) (by decide) (by decide))
    (still_of_noGlobals _ (by decide +kernel))
    (isHelper_of_simple "fir_big_numeric_integer_high" (by decide) (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

private theorem posRawAllocBigHelpers_props :
    ∀ f ∈ posRawAllocBigHelpers, HelperProps f := by
  intro f hf
  simp only [posRawAllocBigHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact helperProps_of_readInv LinkerNatArith.bigValidateCommon_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigValidateNatural_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigNaturalCount_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigNaturalLow_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigNaturalHigh_invariants
  · exact bigIntegerCount_props
  · exact bigIntegerLow_props
  · exact bigIntegerHigh_props
  · exact helperProps_of_readInv LinkerNatArith.bigMagnitudeCount_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigMagnitudeLow_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigMagnitudeHigh_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigAllocate_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigCompareAt_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigCompare_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigSumCarryFrom_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigWriteSumFrom_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigDifferenceScanFrom_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigWriteDifferenceFrom_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigDifferenceLow_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigDifferenceHigh_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigNatAdd_invariants
  · exact helperProps_of_readInv LinkerNatArith.bigNatSub_invariants

private theorem strHelper_props_of_extractGroup {f : FwFunction} (hf : f ∈ stringExtractGroup 0)
    (hFree : Linker.Free f.name) (hStill : Still f.body) (hHelper : isHelper f.name = true)
    (hNe : f.body ≠ []) : HelperProps f :=
  ⟨hFree, hStill, (stringExtractGroup_group 0 f hf).1, hHelper, hNe⟩

private theorem nextStrDeps_props : ∀ f ∈ nextStrDeps, HelperProps f := by
  intro f hf
  simp only [nextStrDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine helperProps_of_noCall_or_helpers free_allSixHelpers.2.2.1 still_allSixHelpers.2.2.1
      isHelper_allSixHelpers.2.2.1 (by decide) (by decide +kernel) ?_
    intro n hn
    have hD : declCalls ResidentString.rawNextFunction.body = [ResidentString.nextFunction.name] := rfl
    rw [hD] at hn; cases List.mem_singleton.mp hn
    refine ⟨isHelper_allSixHelpers.2.2.2.1, ?_⟩
    simp [ResidentString.nextFunction, ResidentString.rawNextFunction,
      stringExtName_internalNext, stringExtName_rawNext]
  · refine helperProps_of_noCall_or_helpers free_allSixHelpers.2.2.2.1 still_allSixHelpers.2.2.2.1
      isHelper_allSixHelpers.2.2.2.1 (by decide) (by decide +kernel) ?_
    intro n hn
    have hD : declCalls ResidentString.nextFunction.body = [
        ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
        ResidentBigNumeric.externalName `Nat.add, ResidentString.utf8WidthName,
        ResidentString.makeNatural32Name, ResidentBigNumeric.externalName `Nat.add] := rfl
    rw [hD, bigExtName_natAdd_eq] at hn
    simp only [ResidentString.nextFunction, stringExtName_internalNext,
      List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, by decide⟩
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact helperProps_of_readInv LinkerStringRead.stringMakeNat32_invariants

private theorem prevStrDeps_props : ∀ f ∈ prevStrDeps, HelperProps f := by
  intro f hf
  simp only [prevStrDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · refine helperProps_of_noCall_or_helpers free_allSixHelpers.2.2.2.2.1 still_allSixHelpers.2.2.2.2.1
      isHelper_allSixHelpers.2.2.2.2.1 (by decide) (by decide +kernel) ?_
    intro n hn
    have hD : declCalls ResidentString.rawPrevFunction.body = [
        ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentBigNumeric.externalName `Nat.sub,
        ResidentString.byteLengthName, ResidentString.makeNatural32Name,
        ResidentString.isBoundaryName, ResidentString.makeNatural32Name] := rfl
    rw [hD, bigExtName_natSub_eq] at hn
    simp only [ResidentString.rawPrevFunction, stringExtName_rawPrev,
      List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, by decide⟩
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact helperProps_of_readInv LinkerStringRead.stringMakeNat32_invariants

private theorem extractStrDeps_props : ∀ f ∈ extractStrDeps, HelperProps f := by
  intro f hf
  simp only [extractStrDeps, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact strHelper_props_of_extractGroup (by simp [stringExtractGroup])
      free_allSixHelpers.2.2.2.2.2.1 still_allSixHelpers.2.2.2.2.2.1
      isHelper_allSixHelpers.2.2.2.2.2.1 (by decide)
  · exact strHelper_props_of_extractGroup (by simp [stringExtractGroup])
      free_allSixHelpers.2.2.2.2.2.2.1 still_allSixHelpers.2.2.2.2.2.2.1
      isHelper_allSixHelpers.2.2.2.2.2.2.1 (by decide)
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_readGroup (by simp [stringPosRawReadGroup])
  · exact strHelper_props_of_extractGroup (by simp [stringExtractGroup])
      (free_of_name _ "fir_string_allocate_capacity" rfl (by decide) (by decide) (by decide))
      (still_of_noGlobals _ (by decide +kernel))
      (isHelper_of_simple "fir_string_allocate_capacity" (by decide) (by decide)) (by decide)
  · exact strHelper_props_of_extractGroup (by simp [stringExtractGroup])
      (free_of_name _ "fir_string_allocate" rfl (by decide) (by decide) (by decide))
      (still_of_noGlobals _ (by decide +kernel))
      (isHelper_of_simple "fir_string_allocate" (by decide) (by decide)) (by decide)
  · exact strHelper_props_of_extractGroup (by simp [stringExtractGroup])
      (free_of_name _ "fir_string_copy_bytes" rfl (by decide) (by decide) (by decide))
      (still_of_noGlobals _ (by decide +kernel))
      (isHelper_of_simple "fir_string_copy_bytes" (by decide) (by decide)) (by decide)

private theorem posRawAllocGroup_props {d : Name} (h : IsPosRawAllocDecl d) :
    ∀ f ∈ posRawAllocGroup d, HelperProps f := by
  intro f hf
  simp only [posRawAllocGroup, List.mem_append] at hf
  rcases hf with (hS | hB) | hN
  · rcases h with rfl | rfl | rfl
    · exact nextStrDeps_props f (by simpa using hS)
    · have h1 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.next := by decide
      exact prevStrDeps_props f (by simpa [h1] using hS)
    · have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
      have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
      exact extractStrDeps_props f (by simpa [h1, h2] using hS)
  · exact posRawAllocBigHelpers_props f hB
  · exact posRawAllocNumHelpers_props f hN

theorem posRawAllocGroup_free {d : Name} (h : IsPosRawAllocDecl d) :
    ∀ f ∈ posRawAllocGroup d, Linker.Free f.name :=
  fun f hf => (posRawAllocGroup_props h f hf).free

theorem posRawAllocGroup_still {d : Name} (h : IsPosRawAllocDecl d) :
    ∀ f ∈ posRawAllocGroup d, Still f.body :=
  fun f hf => (posRawAllocGroup_props h f hf).still

set_option maxRecDepth 2048 in
private theorem allocFn_noCalls (g : Nat) :
    hasRuntimeCall (ResidentAllocator.allocateFunction g).body = false ∧
    declCalls (ResidentAllocator.allocateFunction g).body = [] := by
  constructor <;> rfl

private theorem oomFn_noCalls (g : Nat) :
    hasRuntimeCall (ResidentAllocator.oomTrapFunction g).body = false ∧
    declCalls (ResidentAllocator.oomTrapFunction g).body = [] := by
  constructor <;> rfl

/-- Closed `Group` for the 2 allocator functions `ResidentAllocator.{allocateFunction g, oomTrapFunction g}`. -/
private theorem allocPair_group (g : Nat) :
    Group [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g] := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨allocateFunction_settled g, calls_of_declCalls _ (allocFn_noCalls g).1 fun _ hn => by
      rw [(allocFn_noCalls g).2] at hn; cases hn⟩
  · exact ⟨oomTrapFunction_settled g, calls_of_declCalls _ (oomFn_noCalls g).1 fun _ hn => by
      rw [(oomFn_noCalls g).2] at hn; cases hn⟩

private theorem group_of_declCalls {fs : List FwFunction} {ns : List Name}
    (hSet : ∀ f ∈ fs, Settled f)
    (hNames : fs.map (·.name) = ns)
    (hCalls : ∀ f ∈ fs, hasRuntimeCall f.body = false ∧ ∀ n ∈ declCalls f.body, n ∈ ns) :
    Group fs := by
  intro f hf
  refine ⟨hSet f hf, ?_⟩
  obtain ⟨hNoRt, hIn⟩ := hCalls f hf
  refine calls_of_declCalls f.body hNoRt fun n hn => ?_
  have hMem : n ∈ fs.map (·.name) := hNames ▸ hIn n hn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hMem
  exact ⟨g, hg, rfl⟩

/-- Closed `Group` for `allocPair g ++ posRawAllocNumHelpers`. -/
private theorem allocNum_group (g : Nat) :
    Group (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
      posRawAllocNumHelpers) := by
  refine group_of_declCalls
    (ns := [ResidentAllocator.allocateName, ResidentAllocator.oomTrapName,
      ResidentNumeric.allocateOneLimbName, ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName, ResidentNumeric.makeNaturalName,
      ResidentNumeric.naturalSumName]) ?_ rfl ?_
  · intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact allocateFunction_settled g
    · exact oomTrapFunction_settled g
    · exact (posRawAllocNumHelpers_props f hf).settled
  · intro f hf
    simp only [posRawAllocNumHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(allocFn_noCalls g).1, fun _ hn => by rw [(allocFn_noCalls g).2] at hn; cases hn⟩
    · exact ⟨(oomFn_noCalls g).1, fun _ hn => by rw [(oomFn_noCalls g).2] at hn; cases hn⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩

/-- Closed `Group` for `allocPair g ++ posRawAllocBigHelpers ++ posRawAllocNumHelpers`. -/
private theorem allocBigNum_group (g : Nat) :
    Group (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
      (posRawAllocBigHelpers ++ posRawAllocNumHelpers)) := by
  have hNames : (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
      (posRawAllocBigHelpers ++ posRawAllocNumHelpers)).map (·.name) = [
      ResidentAllocator.allocateName, ResidentAllocator.oomTrapName,
      ResidentBigNumeric.validateCommonName, ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName, ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName, ResidentBigNumeric.integerCountName,
      ResidentBigNumeric.integerLowName, ResidentBigNumeric.integerHighName,
      ResidentBigNumeric.magnitudeCountName, ResidentBigNumeric.magnitudeLowName,
      ResidentBigNumeric.magnitudeHighName, ResidentBigNumeric.allocateName,
      ResidentBigNumeric.compareAtName, ResidentBigNumeric.compareName,
      ResidentBigNumeric.sumCarryFromName, ResidentBigNumeric.writeSumFromName,
      ResidentBigNumeric.differenceScanFromName, ResidentBigNumeric.writeDifferenceFromName,
      ResidentBigNumeric.differenceLowName, ResidentBigNumeric.differenceHighName,
      `fir_big_ext_Nat_add, `fir_big_ext_Nat_sub,
      ResidentNumeric.allocateOneLimbName, ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName, ResidentNumeric.makeNaturalName,
      ResidentNumeric.naturalSumName] := by
    simp only [posRawAllocBigHelpers, posRawAllocNumHelpers, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil,
      ResidentAllocator.allocateFunction, ResidentAllocator.oomTrapFunction,
      ResidentBigNumeric.validateCommonFunction, ResidentBigNumeric.validateNaturalFunction,
      ResidentBigNumeric.naturalCountFunction, ResidentBigNumeric.naturalLowFunction,
      ResidentBigNumeric.naturalHighFunction, ResidentBigNumeric.integerCountFunction,
      ResidentBigNumeric.integerLowFunction, ResidentBigNumeric.integerHighFunction,
      ResidentBigNumeric.magnitudeCountFunction, ResidentBigNumeric.magnitudeLowFunction,
      ResidentBigNumeric.magnitudeHighFunction, ResidentBigNumeric.allocateFunction,
      ResidentBigNumeric.compareAtFunction, ResidentBigNumeric.compareFunction,
      ResidentBigNumeric.sumCarryFromFunction, ResidentBigNumeric.writeSumFromFunction,
      ResidentBigNumeric.differenceScanFromFunction, ResidentBigNumeric.writeDifferenceFromFunction,
      ResidentBigNumeric.differenceLowFunction, ResidentBigNumeric.differenceHighFunction,
      ResidentBigNumeric.natAddFunction, ResidentBigNumeric.natSubFunction,
      ResidentNumeric.allocateOneLimbFunction, ResidentNumeric.naturalLowFunction,
      ResidentNumeric.naturalHighFunction, ResidentNumeric.makeNaturalFunction,
      ResidentNumeric.naturalSumFunction,
      bigExtName_natAdd_eq, bigExtName_natSub_eq]; rfl
  refine group_of_declCalls ?_ hNames ?_
  · intro f hf
    simp only [List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | rfl | hB | hN
    · exact allocateFunction_settled g
    · exact oomTrapFunction_settled g
    · exact (posRawAllocBigHelpers_props f hB).settled
    · exact (posRawAllocNumHelpers_props f hN).settled
  · intro f hf
    simp only [posRawAllocBigHelpers, posRawAllocNumHelpers, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact ⟨(allocFn_noCalls g).1, fun _ hn => by rw [(allocFn_noCalls g).2] at hn; cases hn⟩
    · exact ⟨(oomFn_noCalls g).1, fun _ hn => by rw [(oomFn_noCalls g).2] at hn; cases hn⟩
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩

/-- Closed `Group` for `allocPair g ++ posRawAllocGroup d` for any `IsPosRawAllocDecl d`. -/
private theorem allocFull_group {d : Name} (h : IsPosRawAllocDecl d) (g : Nat) :
    Group (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
      posRawAllocGroup d) := by
  intro f hf
  simp only [List.mem_cons, posRawAllocGroup, List.mem_append] at hf
  have hSubBN : ∀ x ∈ (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
      (posRawAllocBigHelpers ++ posRawAllocNumHelpers)),
      x ∈ (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
        posRawAllocGroup d) := by
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hB | hN
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (by simp only [posRawAllocGroup, List.mem_append]; exact .inl (.inr hB)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (by simp only [posRawAllocGroup, List.mem_append]; exact .inr hN))
  rcases hf with rfl | rfl | (hS | hB) | hN
  · obtain ⟨hs, hc⟩ := allocBigNum_group g (ResidentAllocator.allocateFunction g) (by simp)
    exact ⟨hs, hc.imp (fun _ ⟨u, hu, heq⟩ => ⟨u, hSubBN u hu, heq⟩) _⟩
  · obtain ⟨hs, hc⟩ := allocBigNum_group g (ResidentAllocator.oomTrapFunction g) (by simp)
    exact ⟨hs, hc.imp (fun _ ⟨u, hu, heq⟩ => ⟨u, hSubBN u hu, heq⟩) _⟩
  · have hFullMem : f ∈ posRawAllocGroup d := by
      simp only [posRawAllocGroup, List.mem_append]; exact .inl (.inl hS)
    refine ⟨(posRawAllocGroup_props h f hFullMem).settled, ?_⟩
    rcases h with rfl | rfl | rfl
    · simp only [↓reduceIte, nextStrDeps, List.mem_cons, List.not_mem_nil, or_false] at hS
      have hMemD : ∀ u ∈ nextStrDeps ++ posRawAllocBigHelpers ++ posRawAllocNumHelpers,
          u ∈ ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
            posRawAllocGroup ``String.Pos.Raw.next := fun u hu =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa [posRawAllocGroup] using hu))
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
        have hDC : declCalls ResidentString.rawNextFunction.body = [ResidentString.nextFunction.name] := rfl
        rw [hDC] at hn; cases List.mem_singleton.mp hn
        exact ⟨ResidentString.nextFunction, hMemD _ (by simp [nextStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
        have hDC : declCalls ResidentString.nextFunction.body = [
            ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
            ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
            ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
            ResidentBigNumeric.natAddFunction.name, ResidentString.utf8WidthName,
            ResidentString.makeNatural32Name, ResidentBigNumeric.natAddFunction.name] := rfl
        rw [hDC] at hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨ResidentString.validateFunction, hMemD _ (by simp [nextStrDeps]), rfl⟩
        · exact ⟨ResidentBigNumeric.validateNaturalFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentBigNumeric.naturalCountFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalLowFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalHighFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentString.byteLengthFunction, hMemD _ (by simp [nextStrDeps]), rfl⟩
        · exact ⟨ResidentBigNumeric.natAddFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentString.utf8WidthFunction, hMemD _ (by simp [nextStrDeps]), rfl⟩
        · exact ⟨ResidentString.makeNatural32Function, hMemD _ (by simp [nextStrDeps]), rfl⟩
        · exact ⟨ResidentBigNumeric.natAddFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.expectedAllocationFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.validateFunction.body = [ResidentString.expectedAllocationName] := by decide +kernel
          rw [this] at hn; cases List.mem_singleton.mp hn
          exact ⟨ResidentString.expectedAllocationFunction, hMemD _ (by simp [nextStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.byteLengthFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.utf8WidthFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.makeNatural32Function.body = [ResidentNumeric.makeNaturalName] := by decide +kernel
          rw [this] at hn; cases List.mem_singleton.mp hn
          exact ⟨ResidentNumeric.makeNaturalFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
    · have hNe : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.next := by decide
      simp only [hNe, ↓reduceIte, prevStrDeps, List.mem_cons, List.not_mem_nil, or_false] at hS
      have hMemD : ∀ u ∈ prevStrDeps ++ posRawAllocBigHelpers ++ posRawAllocNumHelpers,
          u ∈ ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
            posRawAllocGroup ``String.Pos.Raw.prev := fun u hu =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa [posRawAllocGroup, hNe] using hu))
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
        have hDC : declCalls ResidentString.rawPrevFunction.body = [
            ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
            ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
            ResidentNumeric.naturalHighName, ResidentBigNumeric.natSubFunction.name,
            ResidentString.byteLengthName, ResidentString.makeNatural32Name,
            ResidentString.isBoundaryName, ResidentString.makeNatural32Name] := rfl
        rw [hDC] at hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨ResidentString.validateFunction, hMemD _ (by simp [prevStrDeps]), rfl⟩
        · exact ⟨ResidentBigNumeric.validateNaturalFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentBigNumeric.naturalCountFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalLowFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalHighFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentBigNumeric.natSubFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentString.byteLengthFunction, hMemD _ (by simp [prevStrDeps]), rfl⟩
        · exact ⟨ResidentString.makeNatural32Function, hMemD _ (by simp [prevStrDeps]), rfl⟩
        · exact ⟨ResidentString.isBoundaryFunction, hMemD _ (by simp [prevStrDeps]), rfl⟩
        · exact ⟨ResidentString.makeNatural32Function, hMemD _ (by simp [prevStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.expectedAllocationFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.validateFunction.body = [ResidentString.expectedAllocationName] := by decide +kernel
          rw [this] at hn; cases List.mem_singleton.mp hn
          exact ⟨ResidentString.expectedAllocationFunction, hMemD _ (by simp [prevStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.byteLengthFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.isBoundaryFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.makeNatural32Function.body = [ResidentNumeric.makeNaturalName] := by decide +kernel
          rw [this] at hn; cases List.mem_singleton.mp hn
          exact ⟨ResidentNumeric.makeNaturalFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
    · have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
      have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
      simp only [h1, h2, ↓reduceIte, extractStrDeps, List.mem_cons, List.not_mem_nil, or_false] at hS
      have hMemD : ∀ u ∈ extractStrDeps ++ posRawAllocBigHelpers ++ posRawAllocNumHelpers,
          u ∈ ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
            posRawAllocGroup ``String.Pos.Raw.extract := fun u hu =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa [posRawAllocGroup, h1, h2] using hu))
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
        have hDC : declCalls ResidentString.rawExtractFunction.body = [ResidentString.extractFunction.name] := rfl
        rw [hDC] at hn; cases List.mem_singleton.mp hn
        exact ⟨ResidentString.extractFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
        have hDC : declCalls ResidentString.extractFunction.body = [
            ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
            ResidentBigNumeric.validateNaturalName, ResidentString.byteLengthName,
            ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
            ResidentNumeric.naturalHighName, ResidentString.allocateName,
            ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
            ResidentNumeric.naturalHighName, ResidentString.allocateName,
            ResidentString.allocateName, ResidentString.isBoundaryName,
            ResidentString.allocateName, ResidentString.isBoundaryName,
            ResidentString.allocateName, ResidentString.copyBytesName] := by decide +kernel
        rw [hDC] at hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨ResidentString.validateFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentBigNumeric.validateNaturalFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentBigNumeric.validateNaturalFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentString.byteLengthFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentBigNumeric.naturalCountFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalLowFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalHighFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentString.allocateFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentBigNumeric.naturalCountFunction, hMemD _ (by simp [posRawAllocBigHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalLowFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentNumeric.naturalHighFunction, hMemD _ (by simp [posRawAllocNumHelpers]), rfl⟩
        · exact ⟨ResidentString.allocateFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentString.allocateFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentString.isBoundaryFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentString.allocateFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentString.isBoundaryFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentString.allocateFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentString.copyBytesFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.expectedAllocationFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.validateFunction.body = [ResidentString.expectedAllocationName] := by decide +kernel
          rw [this] at hn; cases List.mem_singleton.mp hn
          exact ⟨ResidentString.expectedAllocationFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.byteLengthFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.isBoundaryFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
        have hDC : declCalls ResidentString.allocateCapacityFunction.body = [
            ResidentAllocator.oomTrapName, ResidentString.expectedAllocationName,
            ResidentAllocator.allocateName] := by decide +kernel
        rw [hDC] at hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact ⟨ResidentAllocator.oomTrapFunction g, by simp, rfl⟩
        · exact ⟨ResidentString.expectedAllocationFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
        · exact ⟨ResidentAllocator.allocateFunction g, by simp, rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.allocateFunction.body = [ResidentString.allocateCapacityName] := by decide +kernel
          rw [this] at hn; cases List.mem_singleton.mp hn
          exact ⟨ResidentString.allocateCapacityFunction, hMemD _ (by simp [extractStrDeps]), rfl⟩
      · refine calls_of_declCalls _ (by decide +kernel) fun n hn => by
          have : declCalls ResidentString.copyBytesFunction.body = [] := by decide +kernel
          rw [this] at hn; cases hn
  · obtain ⟨hs, hc⟩ := allocBigNum_group g f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hB)))
    exact ⟨hs, hc.imp (fun _ ⟨u, hu, heq⟩ => ⟨u, hSubBN u hu, heq⟩) _⟩
  · obtain ⟨hs, hc⟩ := allocBigNum_group g f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hN)))
    exact ⟨hs, hc.imp (fun _ ⟨u, hu, heq⟩ => ⟨u, hSubBN u hu, heq⟩) _⟩

/-! ### Step installation & `RunInvariant` for full allocating groups -/

private theorem allocator_installs_pair {m out : FwModule}
    (ok : applyStep false .allocator m = .ok out) :
    ∃ g, Has out.functions [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g] := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  have hPost : Post (fun out =>
      ∃ g, Has out.functions [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g])
      (ResidentAllocator.install m false) := by
    unfold ResidentAllocator.install
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      refine ⟨m.cacheGlobalCount + m.globals.size, fun f hf => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;>
        exact ⟨_, Array.mem_append_right _ (by simp [ResidentAllocator.functions]), .refl _⟩
  exact hPost out ok'

private theorem numericAvailable_installs_posRawAllocNum {m out : FwModule}
    (ok : applyStep false .numericAvailable m = .ok out) :
    Has out.functions posRawAllocNumHelpers := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  have hPost : Post (fun out => Has out.functions posRawAllocNumHelpers)
      (ResidentNumeric.internalizeAvailable m false) := by
    unfold ResidentNumeric.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    post
    intro f hf
    refine ⟨f, Array.mem_append_left _ (Array.mem_append_right _ ?_), .refl f⟩
    simp only [posRawAllocNumHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [ResidentNumeric.internalFunctions]
  exact hPost out ok'

private theorem bigNumeric_installs_posRawAllocBig {m out : FwModule}
    (ok : applyStep false .bigNumeric m = .ok out) :
    Has out.functions posRawAllocBigHelpers := by
  obtain ⟨hInt, hExt⟩ := LinkerNatArith.bigNumeric_step_installs_all ok
  intro f hf
  simp only [posRawAllocBigHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions]), .refl _⟩
  · exact ⟨_, hExt _ (by simp [ResidentBigNumeric.externalFunctions]), .refl _⟩
  · exact ⟨_, hExt _ (by simp [ResidentBigNumeric.externalFunctions]), .refl _⟩

private def posRawAllocStrDeps (d : Name) : List FwFunction :=
  if d = ``String.Pos.Raw.next then nextStrDeps
  else if d = ``String.Pos.Raw.prev then prevStrDeps
  else extractStrDeps

private theorem steps_allocPair_has :
    ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → .allocator ∈ xs →
      applySteps false xs m = .ok p →
      ∃ g, Has p.functions [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g]
  | [], _, _, _, hm, _ => nomatch hm
  | s :: xs, m, p, plain, hm, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    have plainRest : ∀ t ∈ xs, isTailCallStep t = false :=
      fun t ht => plain t (List.mem_cons_of_mem _ ht)
    by_cases hs : s = .allocator
    · subst hs
      obtain ⟨g, hHas⟩ := allocator_installs_pair first
      have hTr := steps_track (W := fun _ => False) xs
        (fun t ht => ⟨plainRest t ht, fun _ h => h.elim⟩) a p rest
      exact ⟨g, has_of_stay hHas (fun f hf => (allocPair_group g f hf).1) hTr.stay⟩
    · exact steps_allocPair_has plainRest ((List.mem_cons.mp hm).resolve_left (Ne.symm hs)) rest

private theorem steps_numAlloc_has :
    ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → .numericAvailable ∈ xs →
      applySteps false xs m = .ok p → Has p.functions posRawAllocNumHelpers
  | [], _, _, _, hm, _ => nomatch hm
  | s :: xs, m, p, plain, hm, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    have plainRest : ∀ t ∈ xs, isTailCallStep t = false :=
      fun t ht => plain t (List.mem_cons_of_mem _ ht)
    by_cases hs : s = .numericAvailable
    · subst hs
      have hHas := numericAvailable_installs_posRawAllocNum first
      have hTr := steps_track (W := fun _ => False) xs
        (fun t ht => ⟨plainRest t ht, fun _ h => h.elim⟩) a p rest
      exact has_of_stay hHas (fun f hf => (posRawAllocNumHelpers_props f hf).settled) hTr.stay
    · exact steps_numAlloc_has plainRest ((List.mem_cons.mp hm).resolve_left (Ne.symm hs)) rest

private theorem steps_bigAlloc_has :
    ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) → .bigNumeric ∈ xs →
      applySteps false xs m = .ok p → Has p.functions posRawAllocBigHelpers
  | [], _, _, _, hm, _ => nomatch hm
  | s :: xs, m, p, plain, hm, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    have plainRest : ∀ t ∈ xs, isTailCallStep t = false :=
      fun t ht => plain t (List.mem_cons_of_mem _ ht)
    by_cases hs : s = .bigNumeric
    · subst hs
      have hHas := bigNumeric_installs_posRawAllocBig first
      have hTr := steps_track (W := fun _ => False) xs
        (fun t ht => ⟨plainRest t ht, fun _ h => h.elim⟩) a p rest
      exact has_of_stay hHas (fun f hf => (posRawAllocBigHelpers_props f hf).settled) hTr.stay
    · exact steps_bigAlloc_has plainRest ((List.mem_cons.mp hm).resolve_left (Ne.symm hs)) rest

private theorem steps_strAlloc_has {d : Name} (hAlloc : IsPosRawAllocDecl d) :
    ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) →
      (∀ s ∈ xs, s ≠ .stringOperations) →
      .stringOperationsAvailable ∈ xs →
      HasExtImport m d →
      applySteps false xs m = .ok p →
      Has p.functions (posRawAllocStrDeps d)
  | [], _, _, _, _, hm, _, _ => nomatch hm
  | s :: xs, m, p, plain, noStr, hm, hImp, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    have plainRest : ∀ t ∈ xs, isTailCallStep t = false :=
      fun t ht => plain t (List.mem_cons_of_mem _ ht)
    have noStrRest : ∀ t ∈ xs, t ≠ .stringOperations :=
      fun t ht => noStr t (List.mem_cons_of_mem _ ht)
    by_cases hs : s = .stringOperationsAvailable
    · subst hs
      obtain ⟨_, hInt, hExt, _, hNxt, hExtr, _⟩ :=
        (string_internalizeAvailable_uncond (.inr hAlloc) first).1 hImp
      have hHasA : Has a.functions (posRawAllocStrDeps d) := by
        rcases hAlloc with rfl | rfl | rfl
        · intro f hf
          simp only [posRawAllocStrDeps, ↓reduceIte, nextStrDeps,
            List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
          · exact ⟨_, hNxt rfl, .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
        · have hNe : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.next := by decide
          intro f hf
          simp only [posRawAllocStrDeps, hNe, ↓reduceIte, prevStrDeps,
            List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
        · have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
          have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
          intro f hf
          simp only [posRawAllocStrDeps, h1, h2, ↓reduceIte, extractStrDeps,
            List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
          · exact ⟨_, hExtr rfl, .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
      have hTr := steps_track (W := fun _ => False) xs
        (fun t ht => ⟨plainRest t ht, fun _ h => h.elim⟩) a p rest
      refine has_of_stay hHasA ?_ hTr.stay
      intro f hf
      have hFull : f ∈ posRawAllocGroup d := by
        simp only [posRawAllocGroup, List.mem_append]; exact .inl (.inl hf)
      exact (posRawAllocGroup_props hAlloc f hFull).settled
    · have hm' : .stringOperationsAvailable ∈ xs :=
        (List.mem_cons.mp hm).resolve_left (Ne.symm hs)
      have hImpA : HasExtImport a d :=
        (step_imports_posRaw (.inr hAlloc) (plain s (by simp)) (noStr s (by simp)) first).2 hs hImp
      exact steps_strAlloc_has hAlloc plainRest noStrRest hm' hImpA rest

/-- Ordering invariant for allocating `String.Pos.Raw` steps: `.allocator` precedes
`.numericAvailable`, `.numericAvailable` precedes `.bigNumeric`, and `.bigNumeric` precedes
`.stringOperationsAvailable`, with `.stringOperations` never appearing. -/
private def AllocChainOrdered : List ResidentLinker.Step → Prop
  | [] => True
  | s :: rest =>
    s ≠ .stringOperations ∧
    (s = .numericAvailable → .allocator ∉ rest) ∧
    (s = .bigNumeric → .allocator ∉ rest ∧ .numericAvailable ∉ rest) ∧
    (s = .stringOperationsAvailable → .allocator ∉ rest ∧ .numericAvailable ∉ rest ∧ .bigNumeric ∉ rest) ∧
    AllocChainOrdered rest

private theorem allocChainOrdered_suffix {xs ss : List ResidentLinker.Step}
    (h : AllocChainOrdered (xs ++ ss)) : AllocChainOrdered ss := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact ih h.2.2.2.2

private theorem allocChainOrdered_noStr {ss : List ResidentLinker.Step}
    (h : AllocChainOrdered ss) : ∀ s ∈ ss, s ≠ .stringOperations := by
  induction ss with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    intro s hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact ih h.2.2.2.2 s hm'

private theorem policy_mem_allocator (art : BinaryArtifact) (entries : Array Name) :
    .allocator ∈ (Linker.artifactFrontPolicy art entries).steps.toList := by
  simp only [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
    Array.toList_append, Array.toList_filter]
  cases getTag : (prepare art.source).runtimeOperations.contains .getTag <;>
    cases shared : (prepare art.source).runtimeOperations.contains .isShared <;>
      simp_all [List.filter, ResidentLinker.closedApplicationFamilySteps]

private theorem tailHas_of_settled {fs : List FwFunction} {m : FwModule} {n : Nat}
    (hSet : ∀ f ∈ fs, Settled f) (hHas : Has m.functions fs) :
    Has (helperTailCalls n m).functions fs := by
  intro f mem
  obtain ⟨g, hGMem, hSame⟩ := hHas f mem
  have hGSet := hSame.settled (hSet f mem)
  obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
  have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
  have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
  unfold helperTailCalls; dsimp only
  by_cases hIdx : i < n
  · exact ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hSame⟩
  · exact ⟨(TailCall.rewriteFunction g).1,
      Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
      hSame.trans (tail_same g hGSet)⟩

private theorem has_combine_pair {fns : Array FwFunction} {g : Nat} {fs : List FwFunction}
    (hPair : Has fns [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g])
    (hFs : Has fns fs) :
    Has fns (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g :: fs) := by
  intro f hf
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | hf
  · exact hPair _ (by simp)
  · exact hPair _ (by simp)
  · exact hFs f hf

private theorem has_of_pair_tail {fns : Array FwFunction} {g : Nat} {fs : List FwFunction}
    (hAll : Has fns (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g :: fs)) :
    Has fns [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g] ∧
    Has fns fs :=
  ⟨fun f hf => by
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
     rcases hf with rfl | rfl
     · exact hAll _ (by simp)
     · exact hAll _ (by simp),
   fun f hf => hAll f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))⟩

/-- Abstract wrapper keeping `AllocChainOrdered` opaque to `whnf` across `artifactFrontPolicy`. -/
structure AllocChainOrder (ss : List ResidentLinker.Step) : Prop where
  ord : AllocChainOrdered ss

private theorem policy_allocChainOrder (art : BinaryArtifact) (entries : Array Name) :
    AllocChainOrder (Linker.artifactFrontPolicy art entries).steps.toList := by
  constructor
  simp only [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
    Array.toList_append, Array.toList_filter]
  cases getTag : (prepare art.source).runtimeOperations.contains .getTag <;>
    cases shared : (prepare art.source).runtimeOperations.contains .isShared <;>
      simp_all [List.filter, ResidentLinker.closedApplicationFamilySteps, AllocChainOrdered]

/-- `RunInvariant` tracking `AllocChainOrder` and staged closed groups through
`.allocator` → `.numericAvailable` → `.bigNumeric` → `.stringOperationsAvailable` so every
imported allocating `String.Pos.Raw` op ships its complete transitive group `posRawAllocGroup d`. -/
def AllocReal (source : FwModule) (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  AllocChainOrder ss ∧
  (.allocator ∈ ss ∨ ∃ g, Has m.functions
    [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g]) ∧
  (.numericAvailable ∈ ss ∨ ∃ g, Has m.functions
    (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
      posRawAllocNumHelpers)) ∧
  (.bigNumeric ∈ ss ∨ ∃ g, Has m.functions
    (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
      (posRawAllocBigHelpers ++ posRawAllocNumHelpers))) ∧
  ∀ d, IsPosRawAllocDecl d → HasExtImport source d →
    (.stringOperationsAvailable ∈ ss ∧ HasExtImport m d) ∨
    ∃ g, Has m.functions
      (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
        posRawAllocGroup d)

private theorem allocPair_real (g : Nat) :
    ∀ f ∈ [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g],
      f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by simp [ResidentAllocator.allocateFunction],
      isHelper_of_simple "fir_heap_alloc" (by decide) (by decide)⟩
  · exact ⟨by simp [ResidentAllocator.oomTrapFunction], isHelper_oomTrapName⟩

private theorem allocChainOrdered_notAfter_num {xs ss : List ResidentLinker.Step}
    (h : AllocChainOrdered (xs ++ ss)) (hm : .numericAvailable ∈ xs) : .allocator ∉ ss := by
  induction xs with
  | nil => cases hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact fun hc => h.2.1 rfl (List.mem_append_right _ hc)
    · exact ih h.2.2.2.2 hm'

private theorem allocChainOrdered_notAfter_big {xs ss : List ResidentLinker.Step}
    (h : AllocChainOrdered (xs ++ ss)) (hm : .bigNumeric ∈ xs) :
    .allocator ∉ ss ∧ .numericAvailable ∉ ss := by
  induction xs with
  | nil => cases hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨fun hc => (h.2.2.1 rfl).1 (List.mem_append_right _ hc),
             fun hc => (h.2.2.1 rfl).2 (List.mem_append_right _ hc)⟩
    · exact ih h.2.2.2.2 hm'

private theorem allocChainOrdered_notAfter_str {xs ss : List ResidentLinker.Step}
    (h : AllocChainOrdered (xs ++ ss)) (hm : .stringOperationsAvailable ∈ xs) :
    .allocator ∉ ss ∧ .numericAvailable ∉ ss ∧ .bigNumeric ∉ ss := by
  induction xs with
  | nil => cases hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨fun hc => (h.2.2.2.1 rfl).1 (List.mem_append_right _ hc),
             fun hc => (h.2.2.2.1 rfl).2.1 (List.mem_append_right _ hc),
             fun hc => (h.2.2.2.1 rfl).2.2 (List.mem_append_right _ hc)⟩
    · exact ih h.2.2.2.2 hm'

private theorem allocReal_runInvariant (source : FwModule) : RunInvariant (AllocReal source) where
  cache {ss m out} h ok := by
    obtain ⟨hOrd, hAl, hNum, hBig, hStr⟩ := h
    have hTr := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
    refine ⟨⟨hOrd.ord.2.2.2.2⟩, ?_, ?_, ?_, fun d hd hSrc => ?_⟩
    · rcases hAl with hm | ⟨g, hHas⟩
      · exact .inl ((List.mem_cons.mp hm).resolve_left (by intro e; cases e))
      · exact .inr ⟨g, has_of_stay hHas (fun f hf => (allocPair_group g f hf).1) hTr.stay⟩
    · rcases hNum with hm | ⟨g, hHas⟩
      · exact .inl ((List.mem_cons.mp hm).resolve_left (by intro e; cases e))
      · exact .inr ⟨g, has_of_stay hHas (fun f hf => (allocNum_group g f hf).1) hTr.stay⟩
    · rcases hBig with hm | ⟨g, hHas⟩
      · exact .inl ((List.mem_cons.mp hm).resolve_left (by intro e; cases e))
      · exact .inr ⟨g, has_of_stay hHas (fun f hf => (allocBigNum_group g f hf).1) hTr.stay⟩
    · rcases hStr d hd hSrc with ⟨hm, hImp⟩ | ⟨g, hHas⟩
      · exact .inl ⟨(List.mem_cons.mp hm).resolve_left (by intro e; cases e),
          (step_imports_posRaw (.inr hd) rfl (by intro e; cases e) ok).2 (by intro e; cases e) hImp⟩
      · exact .inr ⟨g, has_of_stay hHas (fun f hf => (allocFull_group hd g f hf).1) hTr.stay⟩
  tails {s ss m} n tail h := by
    obtain ⟨hOrd, hAl, hNum, hBig, hStr⟩ := h
    refine ⟨⟨hOrd.ord.2.2.2.2⟩, ?_, ?_, ?_, fun d hd hSrc => ?_⟩
    · rcases hAl with hm | ⟨g, hHas⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · simp [isTailCallStep] at tail
        · exact .inl hm'
      · exact .inr ⟨g, tailHas_of_settled (fun f hf => (allocPair_group g f hf).1) hHas⟩
    · rcases hNum with hm | ⟨g, hHas⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · simp [isTailCallStep] at tail
        · exact .inl hm'
      · exact .inr ⟨g, tailHas_of_settled (fun f hf => (allocNum_group g f hf).1) hHas⟩
    · rcases hBig with hm | ⟨g, hHas⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · simp [isTailCallStep] at tail
        · exact .inl hm'
      · exact .inr ⟨g, tailHas_of_settled (fun f hf => (allocBigNum_group g f hf).1) hHas⟩
    · rcases hStr d hd hSrc with ⟨hm, hImp⟩ | ⟨g, hHas⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · simp [isTailCallStep] at tail
        · exact .inl ⟨hm', hImp⟩
      · exact .inr ⟨g, tailHas_of_settled (fun f hf => (allocFull_group hd g f hf).1) hHas⟩
  plan {xs ss m out} plain h ok := by
    obtain ⟨hOrd, hAl, hNum, hBig, hStr⟩ := h
    have hOrd' : AllocChainOrder ss := ⟨allocChainOrdered_suffix hOrd.ord⟩
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at hAl hNum hBig hStr
      exact ⟨hOrd', hAl, hNum, hBig, hStr⟩
    · have hPlainL : ∀ s ∈ xs.toList, isTailCallStep s = false :=
        fun s ms => plain s (Array.mem_toList_iff.mp ms)
      have hAl' : .allocator ∈ ss ∨ ∃ g, Has out.functions
          [ResidentAllocator.allocateFunction g, ResidentAllocator.oomTrapFunction g] := by
        rcases hAl with hm | ⟨g, hHas⟩
        · by_cases hIn : .allocator ∈ xs.toList
          · obtain ⟨g, hP⟩ := steps_allocPair_has hPlainL hIn r.steps
            exact .inr ⟨g, plan_new r hP (allocPair_real g)⟩
          · exact .inl ((List.mem_append.mp hm).resolve_left hIn)
        · exact .inr ⟨g, plan_function r hHas (allocPair_group g)⟩
      have hNum' : .numericAvailable ∈ ss ∨ ∃ g, Has out.functions
          (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
            posRawAllocNumHelpers) := by
        rcases hNum with hm | ⟨g, hHas⟩
        · by_cases hIn : .numericAvailable ∈ xs.toList
          · have hNotAl : .allocator ∉ ss := allocChainOrdered_notAfter_num hOrd.ord hIn
            obtain ⟨g, hPairOut⟩ := hAl'.resolve_left hNotAl
            have hNumP := steps_numAlloc_has hPlainL hIn r.steps
            have hNumOut := plan_new r hNumP fun f hf =>
              ⟨(posRawAllocNumHelpers_props f hf).nonempty, (posRawAllocNumHelpers_props f hf).isHelper⟩
            exact .inr ⟨g, has_combine_pair hPairOut hNumOut⟩
          · exact .inl ((List.mem_append.mp hm).resolve_left hIn)
        · exact .inr ⟨g, plan_function r hHas (allocNum_group g)⟩
      have hBig' : .bigNumeric ∈ ss ∨ ∃ g, Has out.functions
          (ResidentAllocator.allocateFunction g :: ResidentAllocator.oomTrapFunction g ::
            (posRawAllocBigHelpers ++ posRawAllocNumHelpers)) := by
        rcases hBig with hm | ⟨g, hHas⟩
        · by_cases hIn : .bigNumeric ∈ xs.toList
          · have ⟨_, hNotNum⟩ := allocChainOrdered_notAfter_big hOrd.ord hIn
            obtain ⟨g, hNumFull⟩ := hNum'.resolve_left hNotNum
            obtain ⟨hPairOut, hNumOut⟩ := has_of_pair_tail hNumFull
            have hBigP := steps_bigAlloc_has hPlainL hIn r.steps
            have hBigOut := plan_new r hBigP fun f hf =>
              ⟨(posRawAllocBigHelpers_props f hf).nonempty, (posRawAllocBigHelpers_props f hf).isHelper⟩
            exact .inr ⟨g, has_combine_pair hPairOut fun f hf =>
              (List.mem_append.mp hf).elim (hBigOut f) (hNumOut f)⟩
          · exact .inl ((List.mem_append.mp hm).resolve_left hIn)
        · exact .inr ⟨g, plan_function r hHas (allocBigNum_group g)⟩
      refine ⟨hOrd', hAl', hNum', hBig', fun d hd hSrc => ?_⟩
      rcases hStr d hd hSrc with ⟨hm, hImp⟩ | ⟨g, hHas⟩
      · have hNoStr : ∀ s ∈ xs.toList, s ≠ .stringOperations := fun s hs =>
          allocChainOrdered_noStr hOrd.ord s (List.mem_append_left _ hs)
        by_cases hIn : .stringOperationsAvailable ∈ xs.toList
        · have ⟨_, _, hNotBig⟩ := allocChainOrdered_notAfter_str hOrd.ord hIn
          obtain ⟨g, hBigFull⟩ := hBig'.resolve_left hNotBig
          obtain ⟨hPairOut, hBNOut⟩ := has_of_pair_tail hBigFull
          have hStrP := steps_strAlloc_has hd hPlainL hNoStr hIn (by show HasExtImport m d; exact hImp) r.steps
          have hStrOut := plan_new r hStrP fun f hf =>
            have hFull : f ∈ posRawAllocGroup d := by
              simp only [posRawAllocGroup, List.mem_append]; exact .inl (.inl hf)
            ⟨(posRawAllocGroup_props hd f hFull).nonempty, (posRawAllocGroup_props hd f hFull).isHelper⟩
          refine .inr ⟨g, has_combine_pair hPairOut fun f hf => ?_⟩
          simp only [posRawAllocGroup, List.mem_append] at hf
          rcases hf with (hS | hB) | hN
          · exact hStrOut f hS
          · exact hBNOut f (List.mem_append_left _ hB)
          · exact hBNOut f (List.mem_append_right _ hN)
        · have hInSs : .stringOperationsAvailable ∈ ss := (List.mem_append.mp hm).resolve_left hIn
          have hImpFwd : ∀ {ys : List ResidentLinker.Step} {a b : FwModule},
              (∀ t ∈ ys, isTailCallStep t = false) → (∀ t ∈ ys, t ≠ .stringOperations) →
              .stringOperationsAvailable ∉ ys → HasExtImport a d →
              applySteps false ys a = .ok b → HasExtImport b d := by
            intro ys
            induction ys with
            | nil => intro _ _ _ _ _ ha ok; rw [applySteps] at ok; cases ok; exact ha
            | cons t ts ih =>
              intro a b pl ns nsa ha ok
              rw [applySteps] at ok
              obtain ⟨mid, h1, h2⟩ := Linker.bind_ok ok
              have hTne : t ≠ .stringOperationsAvailable := fun eq => nsa (eq ▸ by simp)
              have hMid := (step_imports_posRaw (.inr hd) (pl t (by simp)) (ns t (by simp)) h1).2 hTne ha
              exact ih (fun u hu => pl u (List.mem_cons_of_mem _ hu))
                (fun u hu => ns u (List.mem_cons_of_mem _ hu))
                (fun hm => nsa (List.mem_cons_of_mem _ hm)) hMid h2
          rcases applyPersistentPlan_extImport_iff (n := d) ok with rfl | ⟨p', hSteps', hIff'⟩
          · exact .inl ⟨hInSs, hImp⟩
          · exact .inl ⟨hInSs, hIff'.mpr (hImpFwd hPlainL hNoStr hIn (by show HasExtImport m d; exact hImp) hSteps')⟩
      · exact .inr ⟨g, plan_function r hHas (allocFull_group hd g)⟩

/-- Full-group `Make` relation for a single allocating `String.Pos.Raw` op `d0`
(`fs = posRawAllocGroup d0`, head = `posRawHelper d0`). -/
def posRawAllocMakeFor (d0 : Name) : Make := fun source t p fs =>
  t = .declaration d0 ∧ HasExtImport source d0 ∧
    p = [.call (.declaration (posRawHelper d0).name)] ∧ fs = posRawAllocGroup d0

/-- Complete full-group `HelperInstalled` for any single `IsPosRawAllocDecl d0`
(`String.Pos.Raw.next`, `String.Pos.Raw.prev`, or `String.Pos.Raw.extract`). -/
def posRawAllocInstalledFor {d0 : Name} (hAlloc : IsPosRawAllocDecl d0) :
    HelperInstalled (fun t => t = .declaration d0) (posRawAllocMakeFor d0) :=
  HelperInstalled.of_steps NamesInv AllocReal namesInv_invariant allocReal_runInvariant
    (start := by
      intro program entries art p s d _ install front
      have hOrd := policy_stringOrder art entries
      have hChain := policy_allocChainOrder art entries
      have hAlM := policy_mem_allocator art entries
      have ⟨hNumM, hBigM, hStrM⟩ := policy_mem_steps art entries
      have hImpEq : ∀ n, IsPosRawDecl n → (HasExtImport s n ↔ HasExtImport (prepare art.source) n) := fun n hn =>
        (hasExtImport_of_front front).trans (hasExtImport_of_installFunctions
          (fun hEq => hn.not_flat ⟨"panicCore", hEq⟩) install)
      exact ⟨⟨⟨hOrd, fun nm hnm h => (hImpEq nm hnm).mp h⟩, .inl hBigM⟩,
        ⟨hChain, .inl hAlM, .inl hNumM, .inl hBigM,
          fun nm hnm h => .inl ⟨hStrM, (hImpEq nm (.inr hnm)).mpr h⟩⟩⟩)
    (step := by
      rintro source _ rfl s nc light ss m out ⟨⟨hOrd, hImpSub⟩, hBig⟩ run
      by_cases hs : s = .stringOperationsAvailable
      · subst hs
        have hNotBig : .bigNumeric ∉ ss := (hOrd.ord.2.2.1 rfl).2
        have hBigHas : HasNames m.functions bigPosAllHelpers :=
          hBig.resolve_left (fun hm => by
            rcases List.mem_cons.mp hm with hEq | hm'
            · cases hEq
            · exact hNotBig hm')
        by_cases hImp : HasExtImport m d0
        · have hSl := (string_internalizeAvailable_uncond (.inr hAlloc) run).1 hImp |>.1
          have hRoot := posRawHelper_rooted (.inr hAlloc) hBigHas hImp run
          have hHead := posRawAllocGroup_head hAlloc
          refine ⟨[.call (.declaration (posRawHelper d0).name)],
            .inr ⟨posRawAllocGroup d0, ⟨rfl, hImpSub d0 (.inr hAlloc) hImp, rfl, rfl⟩,
              fun f hf => by rw [hHead] at hf; cases Option.some.inj hf; exact hRoot,
              by simp [Calls, CallsOne, hHead]⟩,
            fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          rw [posRawHelper_name (.inr hAlloc)]
          exact ⟨g, there, (slot cells).2⟩
        · have hSl := (string_internalizeAvailable_uncond (.inr hAlloc) run).2 hImp
          refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          exact ⟨g, there, (slot cells).2⟩
      · have hSl := step_keeps_nonString (.inr hAlloc) nc light hOrd.ord.1 hs m out run
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hSl i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro source _ p fs x rfl ⟨_, hSrc, rfl, rfl⟩ ⟨_, _, _, _, hStr⟩ _
      rcases hStr d0 hAlloc hSrc with ⟨hm, _⟩ | ⟨g, hHas⟩
      · cases hm
      · exact (has_of_pair_tail hHas).2)

/-- Complete full-group `HelperInstalled` for `String.Pos.Raw.next`. -/
def nextInstalled :
    HelperInstalled (fun t => t = .declaration ``String.Pos.Raw.next)
      (posRawAllocMakeFor ``String.Pos.Raw.next) :=
  posRawAllocInstalledFor (.inl rfl)

/-- Complete full-group `HelperInstalled` for `String.Pos.Raw.prev`. -/
def prevInstalled :
    HelperInstalled (fun t => t = .declaration ``String.Pos.Raw.prev)
      (posRawAllocMakeFor ``String.Pos.Raw.prev) :=
  posRawAllocInstalledFor (.inr (.inl rfl))

/-- Complete full-group `HelperInstalled` for `String.Pos.Raw.extract`. -/
def extractInstalled :
    HelperInstalled (fun t => t = .declaration ``String.Pos.Raw.extract)
      (posRawAllocMakeFor ``String.Pos.Raw.extract) :=
  posRawAllocInstalledFor (.inr (.inr rfl))

end LinkerSide

/-! ## Section 3: Shared allocating `Natural` helper infrastructure & `posRawAlloc_step_operates` -/

section SharedAllocOps

open FirTalos.Concrete.ResidentNat (retypeRawObjectResultProgram)

/-- Generalized `allocateNatural_released_eq_of_takeNone` for ANY `nVal > maxImmediatePayload`
(1-limb or multi-limb) using `LinkerLiteral.bigNatural_objectWriteSpec`. -/
private theorem allocateNatural_released_eq_of_takeNone_any
    {s s' : MemoryState} {rest' : ReleasedBlockIndex} {addr' : Word32} {nVal : Nat}
    (hLarge : maxImmediatePayload < nVal)
    (hLimbsSmall : (naturalLimbs nVal).length < UInt32.size)
    (hAllocSmall : align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length) < UInt32.size)
    (hTakeNone : ReleasedBlockIndex.takeExact s.released
      (align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length)) = none)
    (hAl : allocateIn (allocateNatural · nVal) s.released s = .ok (s', rest', addr')) :
    rest' = s.released ∧
    (s.FrontierInvariant → s'.heapCursor =
      s.heapCursor + align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length)) := by
  have hSpec := bigNatural_objectWriteSpec hLarge hLimbsSmall hAllocSmall
  unfold allocateIn at hAl
  dsimp only at hAl
  cases hInit : allocateNatural .initial nVal with
  | error _ =>
    rw [hInit] at hAl
    cases hA1 : allocateNatural s nVal with
    | error _ => rw [hA1] at hAl; cases hAl
    | ok pr =>
      rw [hA1] at hAl
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAl
      obtain ⟨rfl, rfl, _⟩ := hAl
      exact ⟨rfl, fun hF => hSpec.cursor s hF hA1⟩
  | ok pr0 =>
    rcases pr0 with ⟨t0, a0⟩
    rw [hInit] at hAl; dsimp only at hAl
    have hCur0 := hSpec.cursor .initial MemoryState.initial_frontierInvariant hInit
    rw [hCur0, Nat.add_sub_cancel_left, hTakeNone] at hAl
    cases hA1 : allocateNatural s nVal with
    | error _ => rw [hA1] at hAl; cases hAl
    | ok pr =>
      rw [hA1] at hAl
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAl
      obtain ⟨rfl, rfl, _⟩ := hAl
      exact ⟨rfl, fun hF => hSpec.cursor s hF hA1⟩

/-- Generalized `alloc_noOomBounded` for ANY `nVal > maxImmediatePayload` (1-limb or multi-limb). -/
private theorem bigAlloc_noOomBounded {n : Wasm.Module} {V : Type}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full cut : Store Unit → Prop}
    {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g)
    {a0 a' : Store Host} {b0 : Store Unit} {s' : MemoryState} {rest' : ReleasedBlockIndex}
    {nVal : Nat} {addr0 : Word32}
    (rel0 : R a0 b0)
    (hLarge : maxImmediatePayload < nVal)
    (hLimbsSmall : (naturalLimbs nVal).length < UInt32.size)
    (hAllocSmall : align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length) < UInt32.size)
    (hTake : ReleasedBlockIndex.takeExact a0.host.runtime.heap.released
      (align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length)) = none)
    (hOomCond :
      UInt32.size ≤ a0.host.runtime.heap.heapCursor +
          align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length) ∨
      b0.mem.pages < pagesFor (a0.host.runtime.heap.heapCursor +
          align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length)) ∧
        b0.memoryCap n 0 < pagesFor (a0.host.runtime.heap.heapCursor +
          align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length)))
    (hAlloc : allocateIn (allocateNatural · nVal) a0.host.runtime.heap.released a0.host.runtime.heap =
      .ok (s', rest', addr0))
    (hCurMatch : a'.host.runtime.heap.heapCursor = s'.heapCursor)
    (hRes : (a'.host.runtime.heap.heapCursor < UInt32.size ∧ b0.memoryCap n 0 = 65536) ∨
      cut (setFrontierStore b0 g ResidentAllocator.oomFrontierMark)) :
    cut (setFrontierStore b0 g ResidentAllocator.oomFrontierMark) := by
  rcases hRes with ⟨hPostCur, hCap65⟩ | hCut
  · exfalso
    have ⟨_, hCurFn⟩ := allocateNatural_released_eq_of_takeNone_any
      hLarge hLimbsSmall hAllocSmall hTake hAlloc
    have hCurEq := hCurFn (alloc.frontier rel0)
    set bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs nVal).length)
    have hEnd : a0.host.runtime.heap.heapCursor + bytes < UInt32.size := by omega
    rcases hOomCond with hGe | ⟨_, hCapLt⟩
    · omega
    · have hPagesLe : pagesFor (a0.host.runtime.heap.heapCursor + bytes) ≤ 65536 := by
        unfold pagesFor wasmPageBytes
        have hU : UInt32.size = 4294967296 := rfl
        omega
      omega
  · exact hCut

/-- Unified 3-arm outcome for `ResidentString.makeNatural32Function` over `HelperStore`
(covers immediate `v ≤ maxImmediatePayload`, 40B reuse/bump, and marked OOM). -/
private theorem makeNatural32_helperStore_outcome
    {V : Type} {tgt : TargetOracle} {n : Wasm.Module} {sm : FwModule}
    {start g allocIdx oneIdx makeIdx mkNat32Idx : Nat}
    {gAlloc gOne gMake gMkNat32 : Wasm.Function}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    (store : HelperStore tgt n start g dispatch descriptors R view full ends)
    (closed : n.imports = []) (mem32 : n.memIs64 = false)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAd : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (hAllocRow : n.funcs[allocIdx]? = some gAlloc)
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneIdx)
    (hOneAd : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (hOneRow : n.funcs[oneIdx]? = some gOne)
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (hMakeAd : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (hMakeRow : n.funcs[makeIdx]? = some gMake)
    (hMk32Ad : FirTalos.function sm ResidentString.makeNatural32Function = .ok gMkNat32)
    (hMk32Row : n.funcs[mkNat32Idx]? = some gMkNat32)
    {a : Store Host} {b : Store Unit} (rel : R a b)
    (v : Nat) (hVLt : v < UInt32.size) :
    (∃ (hFits : v ≤ maxImmediatePayload),
      ∀ tail, Wasm.TerminatesWith {} n mkNat32Idx b (.i32 (UInt32.ofNat v) :: tail)
        (fun st' vs => st' = b ∧ vs = .i32 (UInt32.ofNat (Word32.encodeImmediate v hFits).value) :: tail)) ∨
    (maxImmediatePayload < v ∧
      ((∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit),
          allocateIn (allocateNatural · v) a.host.runtime.heap.released a.host.runtime.heap =
            .ok (s', rest, addr) ∧
          R (setHeap (clearFailure a) s' rest) b' ∧
          ∀ tail, Wasm.TerminatesWith {} n mkNat32Idx b (.i32 (UInt32.ofNat v) :: tail)
            (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat addr.value) :: tail)) ∨
       (ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none ∧
          (UInt32.size ≤ a.host.runtime.heap.heapCursor + 40 ∨
            b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + 40) ∧
              b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + 40)) ∧
          ∀ tail, ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n mkNat32Idx b (.i32 (UInt32.ofNat v) :: tail) {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable"))) := by
  have hBody : gMkNat32.body = [.localGet 0, .const 0, .call makeIdx] ++
      retypeRawObjectResultProgram 1 2 3 ++
      FirTalos.functionTerminal sm ResidentString.makeNatural32Function :=
    adapted_body_of_map [(ResidentNumeric.makeNaturalName, makeIdx)] hMk32Ad
      (by simp [hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hMk32Ad
  have hNP : gMkNat32.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.makeNatural32Function]
  have hNR : gMkNat32.results.length = 1 := by simp [hSig.2.2, ResidentString.makeNatural32Function]
  have hLoc : gMkNat32.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.makeNatural32Function, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hNotImp : n.imports[mkNat32Idx]? = none := by rw [closed]; rfl
  have hFnd : n.funcs[mkNat32Idx - n.imports.length]? = some gMkNat32 := by rw [closed]; simpa using hMk32Row
  by_cases hFits : v ≤ maxImmediatePayload
  · have hPages : 0 < b.mem.pages := by
      obtain ⟨tm, hRelTm, hMirTm⟩ := (store.allocating.store rel).memory
      have hLeB : heapBase ≤ b.mem.pages * wasmPageBytes := by
        have h1 := Nat.le_trans store.allocating.startBase (store.allocating.startLe rel)
        have h2 : a.host.runtime.heap.heapCursor ≤ tm.memory.size := by
          rw [← hMirTm.cursor]; exact hMirTm.frontier.cursorInBounds
        rw [← hRelTm.size_eq]; exact Nat.le_trans h1 h2
      unfold heapBase wasmPageBytes at hLeB; omega
    exact .inl ⟨hFits, fun tail =>
      makeNatural32_immediate_runs closed hMakeCall hMk32Ad hMk32Row hMakeAd hMakeRow hFits hPages⟩
  · have hLarge : maxImmediatePayload < v := Nat.lt_of_not_ge hFits
    have hValPair : FirTalos.Linking.FixedWidthNat.limbPairValue (UInt32.ofNat v) 0 = v := by
      simp [FirTalos.Linking.FixedWidthNat.limbPairValue, UInt32.toNat_ofNat_of_lt' hVLt]
    have hWrapRun : ∀ (b' : Store Unit) (res : UInt32), 0 < b'.mem.pages →
        Wasm.TerminatesWith {} n makeIdx b [.i32 0, .i32 (UInt32.ofNat v)]
          (fun st' vs => st' = b' ∧ vs = [.i32 res]) →
        ∀ tail, Wasm.TerminatesWith {} n mkNat32Idx b (.i32 (UInt32.ofNat v) :: tail)
          (fun st' vs => st' = b' ∧ vs = .i32 res :: tail) := by
      intro b' res hPg hMk tail
      refine terminatesWith_of_wp_closed closed hMk32Row ?_
      rw [hBody, List.append_assoc]
      have hInitEq : gMkNat32.toLocals ((.i32 (UInt32.ofNat v) :: tail).take gMkNat32.numParams).reverse =
          { params := [.i32 (UInt32.ofNat v)], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
        simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
      rw [hInitEq]
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero,
        Wasm.wp_const_cons]
      refine Wasm.wp_call_tw hMk ?_
      rintro st' _ ⟨rfl, rfl⟩
      refine wp_retypeRaw_append hPg rfl rfl rfl rfl rfl rfl ?_
      simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact ⟨trivial, trivial⟩
    rcases makeNatural_helperStore_outcome store closed mem32
        hAllocCall hAllocAd hAllocRow hOneCall hOneAd hOneRow hMakeAd hMakeRow
        rel (UInt32.ofNat v) 0 (by rw [hValPair]; exact hLarge) with
      ⟨blk, rest, s', b', hAllocIn, hRelKeep, hPosPg, hMakeRun⟩ |
      ⟨s', b', addr, _, hAllocIn, hRelKeep, hPosPg, hMakeRun⟩ |
      ⟨hTakeNone, hOomCond, hMakeOom⟩
    · rw [hValPair] at hAllocIn
      exact .inr ⟨hLarge, .inl ⟨s', rest, blk.address, b', hAllocIn, hRelKeep,
        hWrapRun b' (UInt32.ofNat blk.address.value) hPosPg (hMakeRun [])⟩⟩
    · rw [hValPair] at hAllocIn
      exact .inr ⟨hLarge, .inl ⟨s', a.host.runtime.heap.released, addr, b', hAllocIn, hRelKeep,
        hWrapRun b' (UInt32.ofNat addr.value) hPosPg (hMakeRun [])⟩⟩
    · refine .inr ⟨hLarge, .inr ⟨hTakeNone, hOomCond, fun tail => ?_⟩⟩
      refine traps_of_wp hNotImp hFnd ?_
      rw [hBody, List.append_assoc]
      have hInitEq : gMkNat32.toLocals ((.i32 (UInt32.ofNat v) :: tail).take gMkNat32.numParams).reverse =
          { params := [.i32 (UInt32.ofNat v)], locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
        simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
      rw [hInitEq]
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero,
        Wasm.wp_const_cons]
      exact wp_call_trap (hMakeOom []) rfl

/-- Recover `ResidentAllocator.oomTrapFunction g ∈ art.linked.functions` from `compileBinaryArtifact`,
`HeapStart art.linked g`, and any proof that `ResidentAllocator.oomTrapName` survived dead-code
pruning (e.g., because `ResidentBigNumeric.allocateFunction` calls it)! -/
private theorem oomTrap_in_linked {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {g : Nat}
    (hComp : compileBinaryArtifact program entries = .ok art)
    (hValid : Fir.Wasm.validateModule art.linked = .ok ())
    (hStart : Linker.HeapStart art.linked g)
    (hOomPresent : ∃ h ∈ art.linked.functions, h.name = ResidentAllocator.oomTrapName) :
    ResidentAllocator.oomTrapFunction g ∈ art.linked.functions := by
  obtain ⟨d', hLink⟩ := FirTalos.Linker.compiled_link hComp
  unfold ResidentPanicReport.link at hLink
  obtain ⟨⟨p', d''⟩, hInst, hLink⟩ := boundOk hLink
  dsimp only at hLink
  obtain ⟨l', hLM', hLink⟩ := boundOk hLink
  obtain ⟨r', hRes, hLink⟩ := boundOk hLink
  cases hLink
  have hLM : ResidentLinker.linkModule (Linker.artifactFrontPolicy art entries) p' = .ok l' :=
    CompiledAbi.mapError_ok hLM'
  -- Unfold `ResidentLinker.linkModule` on `artifactFrontPolicy` (`validateEachStep = false`, `publicExports = some ...`)
  have hPolVal : (Linker.artifactFrontPolicy art entries).validateEachStep = false := rfl
  have hPolPub : (Linker.artifactFrontPolicy art entries).publicExports =
      some ((entries.map Fir.Wasm.Symbol.binaryName) ++
        ResidentLinker.allocatorExports.push ResidentPanicReport.resetName) := by
    simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy]
  unfold ResidentLinker.linkModule at hLM
  rw [hPolPub, hPolVal] at hLM
  simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hLM
  split at hLM; · cases hLM
  split at hLM; swap; · cases hLM
  cases hRoute : CachedExport.route p' _ with
  | error _ => rw [hRoute] at hLM; simp [Except.mapError] at hLM
  | ok routed =>
    rw [hRoute] at hLM; simp only [Except.mapError] at hLM
    cases hValR : ResidentCallSite.validateRewrites _ routed with
    | error _ => rw [hValR] at hLM; cases hLM
    | ok _ =>
      rw [hValR] at hLM; dsimp only at hLM
      cases hSTC : sourceTailCalls (Linker.artifactFrontPolicy art entries).steps _ with
      | error _ => rw [hSTC] at hLM; cases hLM
      | ok s' =>
        rw [hSTC] at hLM; dsimp only at hLM
        cases hValS : Fir.Wasm.validateModule s' with
        | error _ => rw [hValS] at hLM; cases hLM
        | ok _ =>
          rw [hValS] at hLM; dsimp only at hLM
          cases hPlan : applyStepsPlanned s'.functions.size
              (Linker.artifactFrontPolicy art entries).steps.toList #[] s' with
          | error _ => rw [hPlan] at hLM; cases hLM
          | ok mid =>
            rw [hPlan] at hLM; dsimp only [transform] at hLM
            cases hPrune : ResidentDeadCode.pruneToExports mid _ false with
            | error _ => rw [hPrune] at hLM; simp [Except.mapError] at hLM
            | ok l0 =>
              rw [hPrune] at hLM; simp only [Except.mapError] at hLM
              cases hPost : checkPostconditions (Linker.artifactFrontPolicy art entries) l0 with
              | error _ => rw [hPost] at hLM; cases hLM
              | ok _ =>
                rw [hPost] at hLM; cases hLM
                -- `AllocReal` runs over `hPlan` to give `Has mid.functions [allocateFunction g₁, oomTrapFunction g₁]`!
                have hFront : Linker.Front (Linker.artifactFrontPolicy art entries) p' s' :=
                  ⟨routed, by rw [hPolPub]; exact hRoute, hSTC, hValS⟩
                have hOrd := policy_allocChainOrder art entries
                have hAlM := policy_mem_allocator art entries
                have ⟨hNumM, hBigM, hStrM⟩ := policy_mem_steps art entries
                have hImpEq : ∀ n, IsPosRawDecl n →
                    (HasExtImport s' n ↔ HasExtImport (prepare art.source) n) := fun n hn =>
                  (hasExtImport_of_front hFront).trans (hasExtImport_of_installFunctions
                    (fun hEq => hn.not_flat ⟨"panicCore", hEq⟩) hInst)
                have hStartReal : AllocReal (prepare art.source)
                    (Linker.artifactFrontPolicy art entries).steps.toList s' :=
                  ⟨hOrd, .inl hAlM, .inl hNumM, .inl hBigM,
                    fun nm hnm h => .inl ⟨hStrM, (hImpEq nm (.inr hnm)).mpr h⟩⟩
                have hMidReal := planned_run (allocReal_runInvariant (prepare art.source))
                  s'.functions.size (Linker.artifactFrontPolicy art entries).steps.toList #[]
                  (by simp) s' mid (by rwa [Array.toList_empty, List.nil_append]) hPlan
                obtain ⟨g₁, hPairMid⟩ := hMidReal.2.1.resolve_left (by simp)
                obtain ⟨kA, hkAMem, hSameA⟩ := hPairMid (ResidentAllocator.allocateFunction g₁) (by simp)
                obtain ⟨kO, hkOMem, hSameO⟩ := hPairMid (ResidentAllocator.oomTrapFunction g₁) (by simp)
                obtain ⟨live, names, at_, old, new, hPruned⟩ := Linker.prune_shape hPrune
                set ρ₁ := Linker.place names at_ old new (l'.cacheGlobalKinds.size + l'.globals.size)
                -- Any `Free` function in `mid.functions` whose name is in `art.linked.functions` survives with `regl ρ₁`!
                have hSurvive : ∀ (k : FwFunction), k ∈ mid.functions → Linker.Free k.name →
                    (∃ h ∈ art.linked.functions, h.name = k.name) →
                    { k with body := Linker.regl ρ₁ k.body } ∈ art.linked.functions := by
                  intro k hkMem hkFree ⟨hL, hLMem, hLName⟩
                  obtain ⟨hB, hBMem, hBName⟩ := Linker.reserveRange_names hRes hLMem
                  rcases Linker.installBounds_names hBMem with hApp | ⟨h0, h0Mem, h0Name⟩
                  · exact absurd (hLName.symm.trans (hBName.symm.trans hApp)) hkFree.2.1
                  · have h0In : h0 ∈ l'.functions.toList := by simpa using h0Mem
                    rw [hPruned.functions] at h0In
                    obtain ⟨k', hk'Filt, rfl⟩ := List.mem_map.mp h0In
                    have hLiveK : live k.name = true := by
                      have := (List.mem_filter.mp hk'Filt).2
                      rwa [show k'.name = k.name from h0Name.trans (hBName.trans hLName)] at this
                    have hInL' : { k with body := Linker.regl ρ₁ k.body } ∈ l'.functions := by
                      have : { k with body := Linker.regl ρ₁ k.body } ∈ l'.functions.toList := by
                        rw [hPruned.functions]
                        exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using hkMem, hLiveK⟩, rfl⟩
                      simpa using this
                    exact Linker.reserveRange_keeps hRes
                      (Linker.installBounds_keeps d' l' hInL' hkFree) hkFree.1
                -- 1. From `allocateFunction g ∈ art.linked.functions`, deduce `ρ₁ g₁ = g`!
                have hAllocFree : Linker.Free kA.name := by
                  rw [hSameA.name]
                  exact free_of_name _ "fir_heap_alloc" rfl (by decide) (by decide) (by decide)
                have hASurv := hSurvive kA hkAMem hAllocFree
                  ⟨ResidentAllocator.allocateFunction g, hStart.allocator, hSameA.name.symm⟩
                have hAEq : { kA with body := Linker.regl ρ₁ kA.body } = ResidentAllocator.allocateFunction g := by
                  obtain ⟨i1, hf1, ha1, _⟩ := Linker.find_name hValid hASurv
                  obtain ⟨i2, hf2, ha2, _⟩ := Linker.find_name hValid hStart.allocator
                  have hNmEq : ({ kA with body := Linker.regl ρ₁ kA.body } : FwFunction).name =
                      (ResidentAllocator.allocateFunction g).name := hSameA.name
                  rw [hNmEq] at hf1
                  cases Option.some.inj (hf1.symm.trans hf2)
                  exact Option.some.inj (ha1.symm.trans ha2)
                have hRhoG : ρ₁ g₁ = g := by
                  have hB := congrArg (fun f : FwFunction => f.body.reverse[2]?) hAEq
                  dsimp only at hB
                  rw [hSameA.body] at hB
                  have hLhs : (Linker.regl ρ₁ (ResidentAllocator.allocateFunction g₁).body).reverse[2]? =
                      some (.globalSet (ρ₁ g₁) .uint32) := by
                    simp [ResidentAllocator.allocateFunction, Linker.regl_append, Linker.regl, Linker.reglOne]
                  have hRhs : (ResidentAllocator.allocateFunction g).body.reverse[2]? =
                      some (.globalSet g .uint32) := by
                    simp [ResidentAllocator.allocateFunction]
                  rw [hLhs, hRhs] at hB
                  cases hB; rfl
                -- 2. From `hOomPresent`, `oomTrapFunction g₁` survives as `oomTrapFunction g`!
                have hOomFree : Linker.Free kO.name := by
                  rw [hSameO.name]
                  exact free_of_name _ "fir_heap_oom" rfl (by decide) (by decide) (by decide)
                have hOSurv := hSurvive kO hkOMem hOomFree (by
                  obtain ⟨h, hh, hNm⟩ := hOomPresent; exact ⟨h, hh, hNm.trans hSameO.name.symm⟩)
                have hOEq : { kO with body := Linker.regl ρ₁ kO.body } = ResidentAllocator.oomTrapFunction g := by
                  have hSameOG : Same (ResidentAllocator.oomTrapFunction g)
                      { kO with body := Linker.regl ρ₁ kO.body } := by
                    refine ⟨hSameO.name, hSameO.params, hSameO.results, hSameO.locals, ?_⟩
                    dsimp only; rw [hSameO.body]
                    simp [ResidentAllocator.oomTrapFunction, Linker.regl, Linker.reglOne, hRhoG]
                  have hLocO : kO.locals = #[] := by
                    have hL := hSameO.locals
                    simp [ResidentAllocator.oomTrapFunction, Linker.slots] at hL
                    exact hL
                  exact same_eq_of_locals_eq hSameOG hLocO
                rwa [hOEq] at hOSurv

/-- Module-congruence for `Fir.Wasm.checkInstructions`: for any `Still` instruction list
(no global get/set), `checkInstructions` depends on the ambient `FwModule` ONLY through
`module.memory.isSome` and `module.callSignature?` on the list's callees. -/
private theorem checkInstructions_congr_module
    {m1 m2 : FwModule} {f : FwFunction} {locals : Fir.Wasm.LocalKinds}
    {labels : List Fir.Wasm.LabelTarget}
    (hMem : m1.memory.isSome = m2.memory.isSome)
    (p : List Ins) (hStill : Still p)
    (hSigs : ∀ t ∈ FirTalos.Renaming.callees p, m1.callSignature? t = m2.callSignature? t)
    (stack? : Option Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstructions { module := m1, function := f, locals := locals, labels := labels } stack? p =
    Fir.Wasm.checkInstructions { module := m2, function := f, locals := locals, labels := labels } stack? p := by
  cases p with
  | nil => rfl
  | cons ins rest =>
    simp only [Fir.Wasm.checkInstructions]
    have hStillHead : ∀ ρ, Linker.reglOne ρ ins = ins := fun ρ => by
      have := hStill ρ; simp [Linker.regl] at this; exact this.1
    have hStillTail : Still rest := fun ρ => by
      have := hStill ρ; simp [Linker.regl] at this; exact this.2
    have hOneAndTail :
        Fir.Wasm.checkInstruction { module := m1, function := f, locals := locals, labels := labels } stack? ins =
          Fir.Wasm.checkInstruction { module := m2, function := f, locals := locals, labels := labels } stack? ins ∧
        (∀ t ∈ FirTalos.Renaming.callees rest, m1.callSignature? t = m2.callSignature? t) := by
      cases ins with
      | call target =>
        have hSig := hSigs target (by simp [FirTalos.Renaming.callees])
        exact ⟨by simp [Fir.Wasm.checkInstruction, Fir.Wasm.CheckContext.callSignature?, hSig],
          fun u hu => hSigs u (by simp [FirTalos.Renaming.callees, hu])⟩
      | globalGet idx k =>
        exfalso; have := hStillHead (fun _ => idx + 1); simp [Linker.reglOne] at this
      | globalSet idx k =>
        exfalso; have := hStillHead (fun _ => idx + 1); simp [Linker.reglOne] at this
      | block l body =>
        have hStillB : Still body := fun ρ => by
          have := hStillHead ρ; simpa [Linker.reglOne] using this
        have hSigsB : ∀ t ∈ FirTalos.Renaming.callees body, m1.callSignature? t = m2.callSignature? t :=
          fun t ht => hSigs t (by simp [FirTalos.Renaming.callees, ht])
        refine ⟨?_, fun u hu => hSigs u (by simp [FirTalos.Renaming.callees, hu])⟩
        simp only [Fir.Wasm.checkInstruction]
        rw [checkInstructions_congr_module hMem body hStillB hSigsB stack?]
      | loop l body =>
        have hStillB : Still body := fun ρ => by
          have := hStillHead ρ; simpa [Linker.reglOne] using this
        have hSigsB : ∀ t ∈ FirTalos.Renaming.callees body, m1.callSignature? t = m2.callSignature? t :=
          fun t ht => hSigs t (by simp [FirTalos.Renaming.callees, ht])
        refine ⟨?_, fun u hu => hSigs u (by simp [FirTalos.Renaming.callees, hu])⟩
        simp only [Fir.Wasm.checkInstruction]
        rw [checkInstructions_congr_module hMem body hStillB hSigsB stack?]
      | ifElse tb eb =>
        have hStillT : Still tb := fun ρ => by
          have := hStillHead ρ; simp [Linker.reglOne] at this; exact this.1
        have hStillE : Still eb := fun ρ => by
          have := hStillHead ρ; simp [Linker.reglOne] at this; exact this.2
        have hSigsT : ∀ t ∈ FirTalos.Renaming.callees tb, m1.callSignature? t = m2.callSignature? t :=
          fun t ht => hSigs t (by simp [FirTalos.Renaming.callees, ht])
        have hSigsE : ∀ t ∈ FirTalos.Renaming.callees eb, m1.callSignature? t = m2.callSignature? t :=
          fun t ht => hSigs t (by simp [FirTalos.Renaming.callees, ht])
        refine ⟨?_, fun u hu => hSigs u (by simp [FirTalos.Renaming.callees, hu])⟩
        simp only [Fir.Wasm.checkInstruction]
        cases stack? with
        | none =>
          simp only [Option.mapM_none, Pure.pure, Except.pure, Bind.bind, Except.bind,
            checkInstructions_congr_module hMem tb hStillT hSigsT none,
            checkInstructions_congr_module hMem eb hStillE hSigsE none]
        | some st =>
          simp only [Option.mapM_some, Functor.map, Except.map, Pure.pure, Except.pure, Bind.bind, Except.bind]
          cases hPop : Fir.Wasm.popKinds f.name st [.uint32] with
          | error e => rfl
          | ok rem =>
            simp only [checkInstructions_congr_module hMem tb hStillT hSigsT (some rem),
              checkInstructions_congr_module hMem eb hStillE hSigsE (some rem)]
      | _ =>
        refine ⟨?_, fun u hu => hSigs u (by simpa [FirTalos.Renaming.callees] using hu)⟩
        first
        | rfl
        | simp [Fir.Wasm.checkInstruction, checkLoadPhysical, checkStorePhysical, hMem]
    rw [hOneAndTail.1]
    cases Fir.Wasm.checkInstruction { module := m2, function := f, locals := locals, labels := labels } stack? ins with
    | error _ => rfl
    | ok fl =>
      dsimp only [Bind.bind, Except.bind]
      rw [checkInstructions_congr_module hMem rest hStillTail hOneAndTail.2 fl.fallthrough]
termination_by sizeOf p

/-- Lightweight stub module carrying the exact literal names & signatures of the helpers called by
`ResidentString.{validate, next, rawPrev}` so `checkInstructions` reduces via `decide +kernel`. -/
private def posRawAllocStubMod : FwModule :=
  let stubFn (nm : Name) (ps rs : Array AbiKind) : FwFunction :=
    { name := nm, params := ps.map (fun k => (⟨`p⟩, k)), results := rs, locals := #[], body := [] }
  { imports := #[]
    exports := #[]
    initializers := #[]
    runtimeOperations := #[]
    memory := some { pagesMin := 1 }
    functions := #[
      stubFn ResidentNumeric.naturalLowName #[.tobject] #[.uint32],
      stubFn ResidentNumeric.naturalHighName #[.tobject] #[.uint32],
      stubFn ResidentBigNumeric.validateNaturalName #[.tobject] #[],
      stubFn ResidentBigNumeric.naturalCountName #[.tobject] #[.uint32],
      stubFn `fir_big_ext_Nat_add #[.tobject, .tobject] #[.tobject],
      stubFn `fir_big_ext_Nat_sub #[.tobject, .tobject] #[.tobject],
      stubFn ResidentString.expectedAllocationName #[.uint32] #[.uint32],
      stubFn ResidentString.validateName #[.object] #[],
      stubFn ResidentString.byteLengthName #[.object] #[.uint32],
      stubFn ResidentString.utf8WidthName #[.uint32] #[.uint32],
      stubFn ResidentString.isBoundaryName #[.object, .uint32, .uint32] #[.uint32],
      stubFn ResidentString.makeNatural32Name #[.uint32] #[.tobject]] }

private theorem optSig_eq_of_beq {s1 : Fir.Wasm.Signature} {o2 : Option Fir.Wasm.Signature}
    (h : (match o2 with | some s2 => s1.params == s2.params && s1.results == s2.results | none => false) = true) :
    some s1 = o2 := by
  cases o2 with
  | none => cases h
  | some s2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases s1; cases s2; simp_all

private theorem declTargets_eq_of_beq {xs : List CallTarget} {ns : List Name}
    (h : (xs == ns.map CallTarget.declaration) = true) : xs = ns.map CallTarget.declaration := by
  induction xs generalizing ns with
  | nil => cases ns with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases ns with
    | nil => cases h
    | cons n ns =>
      cases x with
      | runtime _ =>
        change (false && (xs == ns.map CallTarget.declaration)) = true at h; cases h
      | declaration m =>
        change ((m == n) && (xs == ns.map CallTarget.declaration)) = true at h
        cases hEq : (m == n) <;> simp only [hEq, Bool.false_and, Bool.true_and, Bool.false_eq_true] at h
        rw [beq_iff_eq.mp hEq, ih h]; rfl

private theorem checkInstructions_of_stub {linked : FwModule} {f : FwFunction}
    (hMem : linked.memory.isSome = true)
    (hStill : Still f.body)
    (hSigs : ∀ t ∈ FirTalos.Renaming.callees f.body, linked.callSignature? t = posRawAllocStubMod.callSignature? t)
    (hOk : (match Fir.Wasm.checkInstructions
      { module := posRawAllocStubMod, function := f, locals := (f.params ++ f.locals).toList }
      (some []) f.body with | .ok _ => true | .error _ => false) = true) :
    ∃ flow, Fir.Wasm.checkInstructions
      { module := linked, function := f, locals := (f.params ++ f.locals).toList }
      (some []) f.body = .ok flow := by
  have hMemEq : linked.memory.isSome = posRawAllocStubMod.memory.isSome := by
    rw [hMem]; rfl
  rw [checkInstructions_congr_module hMemEq f.body hStill hSigs (some [])]
  cases hC : Fir.Wasm.checkInstructions
      { module := posRawAllocStubMod, function := f, locals := (f.params ++ f.locals).toList }
      (some []) f.body with
  | error _ => rw [hC] at hOk; cases hOk
  | ok fl => exact ⟨fl, rfl⟩

/-- Shared decoded big-numeric + string core for BOTH `String.Pos.Raw.next` and `String.Pos.Raw.prev`! -/
private theorem decode_bigCore_suite {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    {d0 : Name} (hd0 : IsPosRawAllocDecl d0)
    (hComp : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (hStart : Linker.HeapStart art.linked g)
    (hKept : Kept art.linked.functions (posRawAllocGroup d0))
    (hValStrS : ∃ k ∈ art.linked.functions, Same ResidentString.validateFunction k)
    (hLenS : ∃ k ∈ art.linked.functions, Same ResidentString.byteLengthFunction k)
    (hMkNat32S : ∃ k ∈ art.linked.functions, Same ResidentString.makeNatural32Function k)
    (hNLoS : ∃ k ∈ art.linked.functions, Same ResidentNumeric.naturalLowFunction k)
    (hNHiS : ∃ k ∈ art.linked.functions, Same ResidentNumeric.naturalHighFunction k)
    (hBVNS : ∃ k ∈ art.linked.functions, Same ResidentBigNumeric.validateNaturalFunction k)
    (hBNatCntS : ∃ k ∈ art.linked.functions, Same ResidentBigNumeric.naturalCountFunction k)
    (hMagCntS : ∃ k ∈ art.linked.functions, Same ResidentBigNumeric.magnitudeCountFunction k)
    (hMagLoS : ∃ k ∈ art.linked.functions, Same ResidentBigNumeric.magnitudeLowFunction k)
    (hMagHiS : ∃ k ∈ art.linked.functions, Same ResidentBigNumeric.magnitudeHighFunction k)
    (hBigAllocS : ∃ k ∈ art.linked.functions, Same ResidentBigNumeric.allocateFunction k) :
    ∃ (_ : NatBigCoreInstalled art.linked (translated art.linked rows) g)
      (_ : BigPosCallees art.linked (translated art.linked rows))
      (valStrIdx expIdx lenIdx mkNatIdx : Nat)
      (gValStr gExp gLen gMkNat : Wasm.Function),
      FirTalos.callIndex? art.linked (.declaration ResidentString.validateName) = some valStrIdx ∧
      FirTalos.function art.linked ResidentString.validateFunction = .ok gValStr ∧
      (translated art.linked rows).funcs[valStrIdx]? = some gValStr ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
      FirTalos.function art.linked ResidentString.expectedAllocationFunction = .ok gExp ∧
      (translated art.linked rows).funcs[expIdx]? = some gExp ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.byteLengthName) = some lenIdx ∧
      FirTalos.function art.linked ResidentString.byteLengthFunction = .ok gLen ∧
      (translated art.linked rows).funcs[lenIdx]? = some gLen ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.makeNatural32Name) = some mkNatIdx ∧
      FirTalos.function art.linked ResidentString.makeNatural32Function = .ok gMkNat ∧
      (translated art.linked rows).funcs[mkNatIdx]? = some gMkNat := by
  set linked := art.linked
  set grp := posRawAllocGroup d0
  have step : ∀ {u : FwFunction} (v : FwFunction), v ∈ grp →
      (∃ k ∈ linked.functions, Same u k) →
      .declaration v.name ∈ FirTalos.Renaming.callees u.body →
      ∃ k ∈ linked.functions, Same v k := by
    intro u v hv ⟨k, hk, hSame⟩ hCal
    have hMemV := callee_mem_of_valid d.valid d.closed hk (hSame.body ▸ hCal)
    exact kept_has_member hKept hv hMemV
  have memN : ∀ f, f ∈ posRawAllocNumHelpers → f ∈ grp := fun f hf => by
    simp [grp, posRawAllocGroup, hf]
  have memB : ∀ f, f ∈ posRawAllocBigHelpers → f ∈ grp := fun f hf => by
    simp [grp, posRawAllocGroup, hf]
  have memExp : ResidentString.expectedAllocationFunction ∈ grp := by
    rcases hd0 with rfl | rfl | rfl <;>
      simp [grp, posRawAllocGroup, nextStrDeps, prevStrDeps, extractStrDeps]
  have memValStr : ResidentString.validateFunction ∈ grp := by
    rcases hd0 with rfl | rfl | rfl <;>
      simp [grp, posRawAllocGroup, nextStrDeps, prevStrDeps, extractStrDeps]
  -- Reachable callees from core inputs
  have hExpS := step ResidentString.expectedAllocationFunction memExp hValStrS (by decide +kernel)
  have hMakeNatS := step ResidentNumeric.makeNaturalFunction
    (memN _ (by simp [posRawAllocNumHelpers])) hMkNat32S (by decide +kernel)
  have hOneLimbS := step ResidentNumeric.allocateOneLimbFunction
    (memN _ (by simp [posRawAllocNumHelpers])) hMakeNatS (by decide +kernel)
  have hBVCS := step ResidentBigNumeric.validateCommonFunction
    (memB _ (by simp [posRawAllocBigHelpers])) hBVNS (by decide +kernel)
  have hBLoS := step ResidentBigNumeric.naturalLowFunction
    (memB _ (by simp [posRawAllocBigHelpers])) hBVNS (by decide +kernel)
  have hBHiS := step ResidentBigNumeric.naturalHighFunction
    (memB _ (by simp [posRawAllocBigHelpers])) hBVNS (by decide +kernel)
  have hIntCntS := step ResidentBigNumeric.integerCountFunction
    (memB _ (by simp [posRawAllocBigHelpers])) hMagCntS (by decide +kernel)
  have hIntLoS := step ResidentBigNumeric.integerLowFunction
    (memB _ (by simp [posRawAllocBigHelpers])) hMagLoS (by decide +kernel)
  have hIntHiS := step ResidentBigNumeric.integerHighFunction
    (memB _ (by simp [posRawAllocBigHelpers])) hMagHiS (by decide +kernel)
  -- `oomTrapFunction g ∈ linked.functions` via `ResidentBigNumeric.allocateFunction` calling `oomTrapName`!
  have hOomPresent : ∃ h ∈ linked.functions, h.name = ResidentAllocator.oomTrapName := by
    obtain ⟨kBA, hkBAMem, hBASame⟩ := hBigAllocS
    exact callee_mem_of_valid d.valid d.closed hkBAMem (hBASame.body ▸ (by decide +kernel))
  have hOomMem : ResidentAllocator.oomTrapFunction g ∈ linked.functions :=
    oomTrap_in_linked hComp d.valid hStart hOomPresent
  -- Decode allocator + oomTrap
  obtain ⟨allocIdx, gAlloc, hAllocCall, hAllocAd, hAllocRow⟩ := allocator_in_decoded d hStart
  obtain ⟨oomIdx, gOom, hOomCall, _, hOomAd, hOomRow⟩ := decoded_func_of_mem d hOomMem
  -- Decode `ResidentNumeric` helpers
  obtain ⟨oneIdx, gOne, hOneCall, hOneAd, hOneRow⟩ := decoded_helper_of_kept d hOneLimbS (.inl rfl)
  obtain ⟨makeIdx, gMake, hMakeCall, hMakeAd, hMakeRow⟩ := decoded_helper_of_kept d hMakeNatS (.inr (.inl rfl))
  obtain ⟨nLoIdx, gNLo, hNLoCall, hNLoAd, hNLoRow⟩ := decoded_helper_of_kept d hNLoS (.inr (.inl rfl))
  obtain ⟨nHiIdx, gNHi, hNHiCall, hNHiAd, hNHiRow⟩ := decoded_helper_of_kept d hNHiS (.inr (.inl rfl))
  -- Decode `ResidentBigNumeric` core helpers (keeping `Same` directly!)
  obtain ⟨bigAllocIdx, gBigAlloc, hBigAllocCall, hBigAllocAd, hBigAllocRow⟩ :=
    decoded_helper_of_kept d hBigAllocS (.inl rfl)
  obtain ⟨bNatCntIdx, gBNatCnt, hBNatCntCall, hBNatCntAd, hBNatCntRow⟩ :=
    decoded_helper_of_kept d hBNatCntS (.inr (.inl rfl))
  obtain ⟨magCntIdx, gMagCnt, hMagCntCall, hMagCntAd, hMagCntRow⟩ :=
    decoded_helper_of_kept d hMagCntS (.inr (.inl rfl))
  obtain ⟨intCntIdx, _, hIntCntCall, _, _⟩ := decoded_helper_of_kept d hIntCntS (.inr (.inl rfl))
  obtain ⟨kBVC, hkBVC, hBVCSame⟩ := hBVCS
  obtain ⟨bvcIdx, gBVC, hBVCCall, _, hBVCAd, hBVCRow⟩ := decoded_func_of_mem d hkBVC
  rw [hBVCSame.name] at hBVCCall
  obtain ⟨kBVN, hkBVN, hBVNSame⟩ := hBVNS
  obtain ⟨bvnIdx, gBVN, hBVNCall, _, hBVNAd, hBVNRow⟩ := decoded_func_of_mem d hkBVN
  rw [hBVNSame.name] at hBVNCall
  obtain ⟨kBLo, hkBLo, hBLoSame⟩ := hBLoS
  obtain ⟨bLoIdx, gBLo, hBLoCall, _, hBLoAd, hBLoRow⟩ := decoded_func_of_mem d hkBLo
  rw [hBLoSame.name] at hBLoCall
  obtain ⟨kBHi, hkBHi, hBHiSame⟩ := hBHiS
  obtain ⟨bHiIdx, gBHi, hBHiCall, _, hBHiAd, hBHiRow⟩ := decoded_func_of_mem d hkBHi
  rw [hBHiSame.name] at hBHiCall
  obtain ⟨kILo, hkILo, hILoSame⟩ := hIntLoS
  obtain ⟨iLoIdx, _, hILoCall, _, _, _⟩ := decoded_func_of_mem d hkILo
  rw [hILoSame.name] at hILoCall
  obtain ⟨kIHi, hkIHi, hIHiSame⟩ := hIntHiS
  obtain ⟨iHiIdx, _, hIHiCall, _, _, _⟩ := decoded_func_of_mem d hkIHi
  rw [hIHiSame.name] at hIHiCall
  obtain ⟨kMLo, hkMLo, hMLoSame⟩ := hMagLoS
  obtain ⟨mLoIdx, gMLo, hMLoCall, _, hMLoAd, hMLoRow⟩ := decoded_func_of_mem d hkMLo
  rw [hMLoSame.name] at hMLoCall
  obtain ⟨kMHi, hkMHi, hMHiSame⟩ := hMagHiS
  obtain ⟨mHiIdx, gMHi, hMHiCall, _, hMHiAd, hMHiRow⟩ := decoded_func_of_mem d hkMHi
  rw [hMHiSame.name] at hMHiCall
  -- Decode `ResidentString` core helpers
  have hExpSig : linked.callSignature? (.declaration ResidentString.expectedAllocationName) =
      some ResidentString.expectedAllocationFunction.signature := by
    obtain ⟨_, hk, hs⟩ := hExpS; exact callSignature?_of_closed_same d.valid d.closed hk hs
  obtain ⟨expIdx, gExp, hExpCall, hExpAd, hExpRow⟩ := decoded_helper_of_kept d hExpS (.inl rfl)
  obtain ⟨lenIdx, gLen, hLenCall, hLenAd, hLenRow⟩ := decoded_helper_of_kept d hLenS (.inr (.inl rfl))
  obtain ⟨mkNatIdx, gMkNat, hMkNatCall, hMkNatAd, hMkNatRow⟩ := decoded_helper_of_kept d hMkNat32S (.inl rfl)
  obtain ⟨valStrIdx, gValStr, hValStrCall, hValStrAd, hValStrRow⟩ :=
    decoded_helper_of_kept d hValStrS (.inr (.inr (checkInstructions_of_stub d.hasMemory
      (posRawAllocGroup_still hd0 _ memValStr)
      (fun t ht => by
        have : FirTalos.Renaming.callees ResidentString.validateFunction.body =
            [ResidentString.expectedAllocationName].map CallTarget.declaration :=
          declTargets_eq_of_beq (by decide +kernel)
        rw [this] at ht; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
        rw [hExpSig]; exact optSig_eq_of_beq (by decide +kernel))
      (by decide +kernel))))
  have hClosedT : (translated linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32T : (translated linked rows).memIs64 = false := by
    simp [translated, Wasm.Module.memIs64, hStart.memory]
  let natCore : NatCoreInstalled linked (translated linked rows) := {
    validateCommonIdx := bvcIdx, validateNaturalIdx := bvnIdx, naturalCountIdx := bNatCntIdx,
    naturalLowIdx := bLoIdx, naturalHighIdx := bHiIdx, makeNaturalIdx := makeIdx,
    validateCommonActual := kBVC, validateNaturalActual := kBVN,
    naturalLowActual := kBLo, naturalHighActual := kBHi,
    validateCommonFn := gBVC, validateNaturalFn := gBVN, naturalCountFn := gBNatCnt,
    naturalLowFn := gBLo, naturalHighFn := gBHi, makeNaturalFn := gMake,
    validateCommonFound := hBVCCall, validateNaturalFound := hBVNCall,
    naturalCountFound := hBNatCntCall, naturalLowFound := hBLoCall,
    naturalHighFound := hBHiCall, makeNaturalFound := hMakeCall,
    validateCommonSame := hBVCSame, validateNaturalSame := hBVNSame,
    naturalLowSame := hBLoSame, naturalHighSame := hBHiSame,
    validateCommonAdapted := hBVCAd, validateNaturalAdapted := hBVNAd,
    naturalCountAdapted := hBNatCntAd, naturalLowAdapted := hBLoAd,
    naturalHighAdapted := hBHiAd, makeNaturalAdapted := hMakeAd,
    validateCommonNotImp := by rw [hClosedT]; rfl,
    validateCommonAt := by rw [hClosedT]; simpa using hBVCRow,
    validateNaturalNotImp := by rw [hClosedT]; rfl,
    validateNaturalAt := by rw [hClosedT]; simpa using hBVNRow,
    naturalCountNotImp := by rw [hClosedT]; rfl,
    naturalCountAt := by rw [hClosedT]; simpa using hBNatCntRow,
    naturalLowNotImp := by rw [hClosedT]; rfl,
    naturalLowAt := by rw [hClosedT]; simpa using hBLoRow,
    naturalHighNotImp := by rw [hClosedT]; rfl,
    naturalHighAt := by rw [hClosedT]; simpa using hBHiRow,
    makeNaturalNotImp := by rw [hClosedT]; rfl,
    makeNaturalAt := by rw [hClosedT]; simpa using hMakeRow }
  let big : NatBigCoreInstalled linked (translated linked rows) g := {
    closed := hClosedT, memory32 := hMem32T, core := natCore,
    allocIdx := allocIdx, oomIdx := oomIdx, oneLimbIdx := oneIdx, bigAllocIdx := bigAllocIdx,
    magCountIdx := magCntIdx, magLowIdx := mLoIdx, magHighIdx := mHiIdx,
    intCountIdx := intCntIdx, intLowIdx := iLoIdx, intHighIdx := iHiIdx,
    allocFn := gAlloc, oomFn := gOom, oneLimbFn := gOne, bigAllocFn := gBigAlloc,
    magCountFn := gMagCnt, magLowActual := kMLo, magLowFn := gMLo,
    magHighActual := kMHi, magHighFn := gMHi,
    allocCall := hAllocCall, oomCall := hOomCall, oneLimbCall := hOneCall,
    bigAllocCall := hBigAllocCall, magCountCall := hMagCntCall,
    magLowCall := hMLoCall, magHighCall := hMHiCall,
    intCountCall := hIntCntCall, intLowCall := hILoCall, intHighCall := hIHiCall,
    allocAdapted := hAllocAd, allocFound := hAllocRow,
    oomAdapted := hOomAd, oomFound := hOomRow,
    oneLimbAdapted := hOneAd, oneLimbFound := hOneRow,
    bigAllocAdapted := hBigAllocAd, bigAllocFound := hBigAllocRow,
    magCountAdapted := hMagCntAd, magCountFound := hMagCntRow,
    magLowSame := hMLoSame, magLowAdapted := hMLoAd, magLowFound := hMLoRow,
    magHighSame := hMHiSame, magHighAdapted := hMHiAd, magHighFound := hMHiRow }
  let pos : BigPosCallees linked (translated linked rows) := {
    bigValCommonIdx := bvcIdx, bigValNatIdx := bvnIdx, bigCountIdx := bNatCntIdx,
    bigLowIdx := bLoIdx, bigHighIdx := bHiIdx, numLowIdx := nLoIdx, numHighIdx := nHiIdx,
    bigValCommonActual := kBVC, bigValNatActual := kBVN, bigLowActual := kBLo, bigHighActual := kBHi,
    bigValCommonFn := gBVC, bigValNatFn := gBVN, bigCountFn := gBNatCnt,
    bigLowFn := gBLo, bigHighFn := gBHi, numLowFn := gNLo, numHighFn := gNHi,
    bigValCommonCall := hBVCCall, bigValNatCall := hBVNCall, bigCountCall := hBNatCntCall,
    bigLowCall := hBLoCall, bigHighCall := hBHiCall, numLowCall := hNLoCall, numHighCall := hNHiCall,
    bigValCommonSame := hBVCSame, bigValNatSame := hBVNSame, bigLowSame := hBLoSame, bigHighSame := hBHiSame,
    bigValCommonAdapt := hBVCAd, bigValNatAdapt := hBVNAd, bigCountAdapt := hBNatCntAd,
    bigLowAdapt := hBLoAd, bigHighAdapt := hBHiAd, numLowAdapt := hNLoAd, numHighAdapt := hNHiAd,
    bigValCommonAt := hBVCRow, bigValNatAt := hBVNRow, bigCountAt := hBNatCntRow,
    bigLowAt := hBLoRow, bigHighAt := hBHiRow, numLowAt := hNLoRow, numHighAt := hNHiRow }
  exact ⟨big, pos, valStrIdx, expIdx, lenIdx, mkNatIdx, gValStr, gExp, gLen, gMkNat,
    hValStrCall, hValStrAd, hValStrRow, hExpCall, hExpAd, hExpRow,
    hLenCall, hLenAd, hLenRow, hMkNatCall, hMkNatAd, hMkNatRow⟩

/-- Extract the lowered import signature `#[.object, .tobject] → #[.tobject]` for any `(String, Nat) → Nat`
allocating `String.Pos.Raw` declaration from `Accepted` + `compileBinaryArtifact`. -/
private theorem posRawStep_importSig {mod : Spec.Module} {entries : Array Name} {entry nm : Name}
    {art : BinaryArtifact} {row : Fir.Wasm.Import}
    (acc : Accepted mod entry)
    (comp : compileBinaryArtifact mod.program entries = .ok art)
    (hDecl : ∀ d, mod.program.findDecl? nm = some d → ∀ attr, d.value = .extern attr →
      Spec.isPanicCore nm attr = false ∧
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject] ∧
      d.params.toList.all (·.borrow) = true ∧
      ImpureType.ofExpr? d.type = some .tobject)
    (hMem : row ∈ art.source.imports) (hKey : row.key = .external nm) :
    row.signature.params = #[.object, .tobject] ∧
    row.signature.results = #[.tobject] ∧
    (∀ types, row.externalTypes? = some types → types.isPanicCore = false) := by
  obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key acc comp hMem hKey
  obtain ⟨hNotPanic, hParamTypes, _, hResType⟩ := hDecl d found attr ext
  have dName : d.name = nm := by
    simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
  let types : ExternalTypes := { params := d.params.map (·.type), result := d.type }
  cases hSig : types.signature with
  | error _ => simp [Fir.Wasm.externalImport, types, hSig] at imported
  | ok sig =>
    let meta_ : ExternalTypes :=
      { params := d.params.map (·.type), result := d.type, isPanicCore := Spec.isPanicCore d.name attr }
    let expected : Fir.Wasm.Import := {
      key := .external d.name, moduleName := "lean.extern",
      itemName := Fir.Wasm.Symbol.spelling d.name, signature := sig, externalTypes? := some meta_ }
    have fieldsEq : expected = row := by
      simpa [expected, meta_, Fir.Wasm.externalImport, types, hSig, ext] using imported
    have hSigEq : sig = row.signature := congrArg Fir.Wasm.Import.signature fieldsEq
    have hMetaEq : row.externalTypes? = some meta_ :=
      (congrArg Fir.Wasm.Import.externalTypes? fieldsEq).symm
    let rowTypes : ExternalTypes :=
      { params := d.params.toList.toArray.map (·.type), result := d.type,
        isPanicCore := Spec.isPanicCore d.name attr }
    have hRowSig : rowTypes.signature = .ok row.signature := by
      have hInit : types.signature = .ok row.signature := hSig.trans (congrArg Except.ok hSigEq)
      simpa [rowTypes, ExternalTypes.signature, types, Array.toArray_toList] using hInit
    obtain ⟨hParamAt, hParamSz, hResKinds⟩ :=
      externalTypes_signature_params_list (ps := d.params.toList) (resExpr := d.type)
        (isPanic := Spec.isPanicCore d.name attr) (sig := row.signature) hRowSig
    have hLen : d.params.size = 2 := by
      have := congrArg List.length hParamTypes; simpa using this
    obtain ⟨p0, p1, hPs⟩ := array_to_two hLen
    have hList : d.params.toList = [p0, p1] := by rw [hPs]
    rw [hList] at hParamTypes hParamSz hParamAt
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hParamTypes
    have hP0 : row.signature.params[0]? = some .object := by
      have h := hParamAt 0 p0 .object rfl hParamTypes.1
      simpa [impureTypeToAbiKind?] using h
    have hP1 : row.signature.params[1]? = some .tobject := by
      have h := hParamAt 1 p1 .tobject rfl hParamTypes.2
      simpa [impureTypeToAbiKind?] using h
    have hParamsEq : row.signature.params = #[.object, .tobject] := by
      obtain ⟨k0, k1, hk⟩ := array_to_two (by simpa using hParamSz : row.signature.params.size = 2)
      rw [hk] at hP0 hP1
      have e0 : k0 = .object := Option.some.inj (by simpa using hP0)
      have e1 : k1 = .tobject := Option.some.inj (by simpa using hP1)
      rw [hk, e0, e1]
    have hResultsEq : row.signature.results = #[.tobject] := by
      have hRK := hResKinds
      unfold Fir.Wasm.resultKinds at hRK
      rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type _ hResType] at hRK
      exact (Except.ok.inj hRK).symm
    refine ⟨hParamsEq, hResultsEq, fun t ht => ?_⟩
    cases Option.some.inj (ht.symm.trans hMetaEq)
    simpa [meta_, dName] using hNotPanic

/-- Shared allocating `Operation` bridge over `tableHostIn` + `Mode` for ANY `(String, Nat) → Nat`
`String.Pos.Raw` step operation (`String.Pos.Raw.next` and `String.Pos.Raw.prev`!).
Handles immediate returns, free-list reuse, bump allocation (with/without page growth), AND
marked OOM across BOTH observing and bounded runs! -/
private theorem posRawAlloc_step_operates
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    {l fnIdx start : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl} {gFn : Wasm.Function}
    {nm : Name} {stepFn : String → Nat → Nat}
    {V : Type} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {env' : HostEnv Host} {z : Shape}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (orig : hosted.symbolic.imports[l]? = some row)
    (at_ : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : row.key = .external nm)
    (hNotRead : isArrayRead nm = false)
    (hArgTypes : Spec.argTypes .bits32 nm = some [.string, .nat])
    (hResMode : Spec.resultModeFor nm = .owned)
    (hTableStep : ∀ s' p' c2, Leaf.read (α := String.Pos.Raw) c2 = some ⟨p'⟩ →
      scalarTable nm [.leaf (.string s'), c2] = some (Leaf.give (stepFn s' p')))
    (hDecl : ∀ d', mod.program.findDecl? nm = some d' → ∀ attr, d'.value = .extern attr →
      Spec.isPanicCore nm attr = false ∧
      d'.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject] ∧
      d'.params.toList.all (·.borrow) = true ∧
      ImpureType.ofExpr? d'.type = some .tobject)
    (hFnRow : (translated art.linked rows).funcs[fnIdx]? = some gFn)
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (tableHostIn mod))
      (translated art.linked rows) start g dispatch descriptors R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends)
    (hOutcome : ∀ {a : Store Host} {b : Store Unit} (_ : R a b)
      {t : MemoryState} {ws wp : Word32} {str : String} {posVal : Nat},
      ResidentMemoryRel t b.mem →
      StringAt b.mem ws str →
      NaturalRep t wp posVal →
      LiveNaturalBlock a.host.runtime.heap wp posVal →
      (∃ (hFits : stepFn str posVal ≤ maxImmediatePayload),
        ∀ tail, Wasm.TerminatesWith {} (translated art.linked rows) fnIdx b
          ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
          (fun st' vs => st' = b ∧
            vs = .i32 (UInt32.ofNat (Word32.encodeImmediate (stepFn str posVal) hFits).value) :: tail)) ∨
      (maxImmediatePayload < stepFn str posVal ∧
        (naturalLimbs (stepFn str posVal)).length < UInt32.size ∧
        align8 (headerBytes + naturalLimbBytes * (naturalLimbs (stepFn str posVal)).length) < UInt32.size ∧
        ((∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit),
            allocateIn (allocateNatural · (stepFn str posVal)) a.host.runtime.heap.released a.host.runtime.heap =
              .ok (s', rest, addr) ∧
            R (setHeap (clearFailure a) s' rest) b' ∧
            ∀ tail, Wasm.TerminatesWith {} (translated art.linked rows) fnIdx b
              ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
              (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat addr.value) :: tail)) ∨
         (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
              (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (stepFn str posVal)).length)) = none ∧
            (UInt32.size ≤ a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs (stepFn str posVal)).length) ∨
              b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs (stepFn str posVal)).length)) ∧
                b.memoryCap (translated art.linked rows) 0 < pagesFor (a.host.runtime.heap.heapCursor +
                  align8 (headerBytes + naturalLimbBytes * (naturalLimbs (stepFn str posVal)).length))) ∧
            ∀ tail, ∃ N, ∀ fuel ≥ N,
              Wasm.run fuel (translated art.linked rows) fnIdx b
                ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
                .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable")))) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends z l [.call fnIdx] := by
  set n := translated art.linked rows
  set tables := ClosureTables.ofModule hosted.symbolic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have hEmitted : FirTalos.ExecSteps.Emitted n := BinaryModel.translated_emitted site.bytes
  have hMemImp : row ∈ art.source.imports := by
    rw [← site.imports.same]; exact Array.mem_of_getElem? orig
  obtain ⟨hParams, hResults, hNotPanic⟩ := posRawStep_importSig site.program.accepted site.compiled hDecl hMemImp key
  obtain ⟨types, resOpt, hostRow, hMeta, hResRow, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at site.resolved orig key
  have hResSome : resOpt = some .tobject := by
    have hEq := hResRow.symm.trans hResults
    cases resOpt with
    | none => simp at hEq
    | some k => simpa using hEq
  subst hResSome
  have hOrd : types.isPanicCore = false := hNotPanic types hMeta
  let op : ExternalOperation := {
    name := nm, paramTypes := types.params, resultType := types.result,
    signature := row.signature, isPanicCore := types.isPanicCore }
  have hEnvAt : hosts.env.funcs[l]? = some (externalFn op .tobject) := by
    change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hHostAt]; simp only [Option.map_some, hHostFn]; rfl
  obtain ⟨hf', hEnv'At, hModeRet, hModeTrap⟩ := mode.row hEnvAt
  have hImpResults : imp.results.length = 1 := by
    obtain ⟨_, _, hModEq⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have hMap : hosted.adapted.wasmModule.imports =
        hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports hModEq
    rw [hMap, List.getElem?_map, Array.getElem?_toList, orig] at at_
    simp only [Option.map_some, Option.some.injEq] at at_
    rw [← at_]; simp [FirTalos.importDecl, hResults]
  have unpackHost : ∀ {a : Store Host} {b : Store Unit} (rel : R a b) {ws wp : Word32},
      TypedCall mod tables nm #[.word32 ws, .word32 wp] a.host.runtime.heap →
      ∃ (t : MemoryState) (str : String) (posVal : Nat),
        ResidentMemoryRel t b.mem ∧ StringAt b.mem ws str ∧ NaturalRep t wp posVal ∧
        LiveNaturalBlock a.host.runtime.heap wp posVal ∧
        tableHostIn mod nm #[.word32 ws, .word32 wp] a.host.runtime.heap a.host.runtime.world =
          answerIn a.host.runtime.heap a.host.runtime.world (Leaf.give (stepFn str posVal)) := by
    intro a b rel ws wp hTC
    obtain ⟨q, h, am, hQName, wf, typedQ, hLive, _, hMemRel, hVals⟩ := hTC
    have hPub : q.publicIO = false := (request_private site.program wf fun d found attr ext =>
      (hDecl d (hQName ▸ found) attr ext).1 |> (hQName ▸ ·)).2
    obtain ⟨_, d', found', ext', params', result', _, mode', _, bound'⟩ := wf
    obtain ⟨_, hParamTys', hBorrow', hResTy'⟩ := hDecl d' (hQName ▸ found') _ ext'
    obtain ⟨t, hResMem, hMir⟩ := (store.allocating.store rel).memory
    have hLenArgs : q.args.size = 2 := by
      have hLen := congrArg List.length hParamTys'
      rw [← (Spec.RC.bindParams_typed bound').1, params']
      simpa using hLen
    obtain ⟨v0, v1, hArgsArr⟩ := array_to_two hLenArgs
    have hQArgTypes : Spec.argTypes .bits32 q.name = some [.string, .nat] := hQName ▸ hArgTypes
    simp only [Spec.Request.typed, hPub, hQArgTypes, hArgsArr, Bool.false_or, Bool.and_eq_true,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, Bool.and_true] at typedQ
    have hAd0 : Spec.ArgType.string.admits h v0 = true := by simpa using typedQ.1.1.2.1
    have hAd1 : Spec.ArgType.nat.admits h v1 = true := by simpa using typedQ.1.1.2.2
    have hLive0 : LiveValue h v0 := fun l hp => hLive l (.root (by simp [hArgsArr]) hp)
    have hLive1 : LiveValue h v1 := fun l hp => hLive l (.root (by simp [hArgsArr]) hp)
    obtain ⟨str, hStrC⟩ := content_of_admits_string hAd0 hLive0
    obtain ⟨c2, posVal, hPosC, hReadN⟩ := content_of_admits_nat hAd1 hLive1
    have hReadP : Leaf.read (α := String.Pos.Raw) c2 = some ⟨posVal⟩ := by
      change (Leaf.read (α := Nat) c2).map String.Pos.Raw.mk = some ⟨posVal⟩
      rw [hReadN]; rfl
    have hContents : contents h q.args = some [.leaf (.string str), c2] := by
      simp [contents, hArgsArr, hStrC, hPosC]
    have hCanon : CanonicalNaturalHeap h a.host.runtime.heap am :=
      canonicalNaturalHeap_of_memRel hMir store.allocating.startBase hMemRel
    obtain ⟨lS, cS, hCellS, hLvS, hObjStr, hMapS, hRep⟩ :=
      unpack_string_and_canonical_pos hMir hMemRel.1 hMemRel.2.blocks
        hCanon hLive hVals hContents ⟨c2, rfl, hReadP⟩
    have hStrAt : StringAt b.mem ws str :=
      stringAt_of_heapRel store.allocating.startBase hResMem hMir hMemRel.2 hMemRel.1
        hCellS hLvS hObjStr hMapS
    have hRel1 : SpecValueRel am (.word32 wp) v1 := by
      have := hVals.2 1 (by simp) (by simp [hArgsArr]); simpa [hArgsArr] using this
    have hDec1 : (∃ hb, v1 = .object (.tagged posVal hb)) ∨
        (∃ l c, v1 = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .natural posVal) := by
      cases v1 with
      | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd1
      | object ref =>
        cases ref with
        | tagged n hb =>
          simp only [content, Option.some.injEq] at hPosC; subst hPosC
          have hEq : n = posVal := by simpa [Leaf.read, instLeafNat] using hReadN
          subst hEq; exact .inl ⟨hb, rfl⟩
        | heap locP =>
          obtain ⟨cellP, hCellP, hLvP⟩ := hLive1 locP rfl
          unfold Spec.ArgType.admits Spec.ArgType.admits.kind at hAd1
          rw [hCellP] at hAd1
          cases hObj : cellP.object with
          | natural n =>
            simp [content, hCellP, hLvP, hObj, isLeaf] at hPosC
            subst hPosC
            have hEq : n = posVal := by simpa [Leaf.read, instLeafNat] using hReadN
            subst hEq; exact .inr ⟨locP, cellP, rfl, hCellP, hObj⟩
          | _ => simp [hObj] at hAd1
    have hLiveNat : LiveNaturalBlock a.host.runtime.heap wp posVal :=
      (liveNaturalBlock_of_specValueRel hMir hMemRel.1 hMemRel.2.blocks
        hCanon hRel1 hLive1 hDec1).2
    have hHostAns : tableHostIn mod nm #[.word32 ws, .word32 wp] a.host.runtime.heap a.host.runtime.world =
        answerIn a.host.runtime.heap a.host.runtime.world (Leaf.give (stepFn str posVal)) := by
      obtain ⟨hSameC, hLentEq⟩ := arguments_eq hMemRel.1 (fun v hv l hp => hLive l (.root hv hp)) bound' hVals
      have hOwnedM : (mod.metaOf nm).resultMode = .owned := by
        rw [hQName, (Spec.checkModule_sound (accepted_start site.program.accepted).1).mode found',
          ← hQName, hResMode]
      have hAllLent : allLent d'.params q.args = true := allLent_of_borrow hBorrow'
      have hHasTy : hasType (Leaf.give (stepFn str posVal)) .tobject = true := by
        unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
      have hAns : answerable (Leaf.give (stepFn str posVal)) = true := Leaf.allowed _
      simp only [tableHostIn, hNotRead, Bool.false_eq_true, ↓reduceIte, leafHostIn,
        hQName ▸ found', hOwnedM, show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]
      rw [← params', hLentEq, params', hAllLent]
      simp only [Bool.and_true, ↓reduceIte]
      rw [← params', hSameC, hContents]
      simp only [Option.bind_some, hTableStep str posVal c2 hReadP, hAns, hResTy', Option.any_some,
        hHasTy, Bool.and_true, ↓reduceIte]
    exact ⟨t, str, posVal, hResMem, hStrAt, hRep, hLiveNat, hHostAns⟩
  refine operation_helper hClosed hEmitted hFnRow at_ hEnv'At ?_ ?_
  · -- Returns branch
    intro stA stA' b args vs tail rel hInv'
    obtain ⟨hInv, hResource⟩ := hModeRet rel hInv'
    have hPin := store.pinned rel
    unfold externalFn externalStep at hInv; dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error _ => rw [hDec] at hInv; unfold trap at hInv; cases hInv
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      have hDecObj : decodePhysicalLanes 0 [AbiKind.object, .tobject] args = .ok lanes := by
        simpa [op, hParams] using hDec
      obtain ⟨ws, wp, hArgsEq, hLanesEq⟩ := decodePhysicalLanes_two_i32 rfl hDecObj
      cases hCallInv : stA.host.externals.invoke (concreteExternalRequest op .tobject lanes.toArray)
          stA.host.runtime with
      | error _ => rw [hCallInv] at hInv; unfold trap at hInv; cases hInv
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          unfold ConcreteExternalImpl.invoke at hCallInv
          cases hCall : stA.host.externals.call (concreteExternalRequest op .tobject lanes.toArray)
              stA.host.runtime with
          | error _ => rw [hCall] at hCallInv; simp at hCallInv
          | ok resp =>
            rw [hCall] at hCallInv
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCallInv
            obtain ⟨rfl, rfl⟩ := hCallInv
            have hArrEq : lanes.toArray.map ConcreteValue.ofLaneValue = #[.word32 ws, .word32 wp] := by
              rw [hLanesEq]; simp [ConcreteValue.ofLaneValue]
            rw [hPin] at hCall
            simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
              ↓reduceIte, ExternalOracleReply, op] at hCall
            rw [hArrEq] at hCall
            unfold typedTarget at hCall
            by_cases hTC : TypedCall mod tables nm #[.word32 ws, .word32 wp] stA.host.runtime.heap
            · simp only [hTC, ↓reduceIte] at hCall
              obtain ⟨t, str, posVal, hResMem, hStrAt, hRep, hDisj, hHostAns⟩ := unpackHost rel hTC
              rw [hHostAns] at hCall
              have hObsNone : hostedServices.observe (typedTarget mod tables (tableHostIn mod))
                  ((concreteExternalRequest op .tobject lanes.toArray).event
                    stA.host.runtime.heap stA.host.runtime.world resp.value resp.world) = none := by
                simp only [hostedServices, concreteExternalRequest, ConcreteExternalRequest.event,
                  hOrd, Bool.false_eq_true, ↓reduceIte, typedTarget, op, hArrEq, hHostAns]
                exact typed_answerIn_observe_none _ _ _ _
              have hArgsRev : args.reverse ++ tail =
                  [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail := by
                rw [hArgsEq]; rfl
              rw [hArgsRev]
              rcases hOutcome rel hResMem hStrAt hRep hDisj with
                ⟨hFits, hRun⟩ | ⟨hLarge, hLimbsLt, hAllocLt, hRest⟩
              · -- Immediate arm
                have hGive : Leaf.give (stepFn str posVal) = .tagged (stepFn str posVal) hFits := by
                  simp [Leaf.give, hFits]
                rw [hGive] at hCall
                simp only [answerIn, answer, Except.ok.injEq] at hCall
                cases resp; cases hCall
                refine .inl ?_
                obtain ⟨N, hN⟩ := hRun tail
                refine ⟨N, fun fuel hf => ?_⟩
                obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                exact store.silent rel hObsNone
              · -- Allocating arm
                have hNotFits : ¬ (stepFn str posVal ≤ maxImmediatePayload) := by omega
                have hGive : Leaf.give (stepFn str posVal) = .leaf (.natural (stepFn str posVal)) := by
                  simp [Leaf.give, hNotFits]
                rw [hGive] at hCall
                simp only [answerIn, Primitives.place, allocateLeaf] at hCall
                rcases hRest with ⟨s', rest, addr, b', hAllocIn, hRelKeep, hRun⟩ |
                  ⟨hTakeNone, hOomCond, hOom⟩
                · rw [hAllocIn] at hCall
                  simp only [Except.ok.injEq] at hCall
                  cases resp; cases hCall
                  refine .inl ?_
                  obtain ⟨N, hN⟩ := hRun tail
                  refine ⟨N, fun fuel hf => ?_⟩
                  obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                  refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                  exact alloc_post_rel store hRelKeep hObsNone
                · cases hAl : allocateIn (allocateNatural · (stepFn str posVal))
                      stA.host.runtime.heap.released stA.host.runtime.heap with
                  | error _ =>
                    rw [hAl] at hCall; dsimp only at hCall
                    by_cases hL : wordModulus - stA.host.runtime.heap.heapCursor <
                        cellBytes (.natural (stepFn str posVal)) <;> simp [hL] at hCall
                  | ok tri =>
                    obtain ⟨s', rest', addr'⟩ := tri
                    rw [hAl] at hCall
                    simp only [Except.ok.injEq] at hCall
                    cases resp; cases hCall
                    have hRestEq := (allocateNatural_released_eq_of_takeNone_any hLarge hLimbsLt hAllocLt hTakeNone hAl).1
                    subst hRestEq
                    have hCut := bigAlloc_noOomBounded store.allocating rel hLarge hLimbsLt hAllocLt
                      hTakeNone hOomCond hAl rfl hResource
                    obtain ⟨N, hNOom⟩ := hOom tail
                    exact .inr ⟨N, _, "unreachable", hNOom N (Nat.le_refl _), hCut, (store.allocating.oom rel).2⟩
            · simp only [hTC, ↓reduceIte] at hCall; cases hCall
        · unfold trap at hInv; cases hInv
  · -- Traps branch
    intro stA stA' b args tail msg rel hTrap' ended
    obtain ⟨hTrap, hCut⟩ := hModeTrap rel hTrap' ended
    have hPin := store.pinned rel
    have hExh := store.exhausted stA' ended
    simp only [externalFn, externalStep] at hTrap
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error e =>
      simp only [hDec, trap, HostResult.Trap.injEq] at hTrap
      obtain ⟨rfl, _⟩ := hTrap
      have hNR := decodePhysicalLanes_error_not_runtime hDec
      rcases hExh with ⟨req, hEq⟩ | ⟨w, hEq⟩
      · exact (hNR _ (Option.some.inj hEq)).elim
      · exact (hNR _ (Option.some.inj hEq)).elim
    | ok lanes =>
      rw [hDec] at hTrap
      simp only [ConcreteExternalImpl.invoke] at hTrap
      cases hCall : stA.host.externals.call
          (concreteExternalRequest op .tobject lanes.toArray) stA.host.runtime with
      | ok _ =>
        rw [hCall] at hTrap
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hTrap
        split at hTrap
        · cases hTrap
        · unfold trap at hTrap
          obtain ⟨rfl, _⟩ := HostResult.Trap.inj hTrap
          rcases hExh with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq
      | error e =>
        simp only [hCall, trap] at hTrap
        obtain ⟨rfl, _⟩ := HostResult.Trap.inj hTrap
        have hDecObj : decodePhysicalLanes 0 [AbiKind.object, .tobject] args = .ok lanes := by
          simpa [op, hParams] using hDec
        obtain ⟨ws, wp, hArgsEq, hLanesEq⟩ := decodePhysicalLanes_two_i32 rfl hDecObj
        have hArrEq : lanes.toArray.map ConcreteValue.ofLaneValue = #[.word32 ws, .word32 wp] := by
          rw [hLanesEq]; simp [ConcreteValue.ofLaneValue]
        rw [hPin] at hCall
        simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
          ↓reduceIte, ExternalOracleReply, op] at hCall
        rw [hArrEq] at hCall
        unfold typedTarget at hCall
        by_cases hTC : TypedCall mod tables nm #[.word32 ws, .word32 wp] stA.host.runtime.heap
        · simp only [hTC, ↓reduceIte] at hCall
          obtain ⟨t, str, posVal, hResMem, hStrAt, hRep, hDisj, hHostAns⟩ := unpackHost rel hTC
          rw [hHostAns] at hCall
          have hArgsRev : args.reverse ++ tail =
              [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail := by
            rw [hArgsEq]; rfl
          rw [hArgsRev]
          rcases hOutcome rel hResMem hStrAt hRep hDisj with
            ⟨hFits, _⟩ | ⟨hLarge, _, _, hRest⟩
          · have hGive : Leaf.give (stepFn str posVal) = .tagged (stepFn str posVal) hFits := by
              simp [Leaf.give, hFits]
            rw [hGive] at hCall; simp [answerIn, answer] at hCall
          · have hNotFits : ¬ (stepFn str posVal ≤ maxImmediatePayload) := by omega
            have hGive : Leaf.give (stepFn str posVal) = .leaf (.natural (stepFn str posVal)) := by
              simp [Leaf.give, hNotFits]
            rw [hGive] at hCall
            simp only [answerIn, Primitives.place, allocateLeaf] at hCall
            rcases hRest with ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hOom⟩
            · rw [hAllocIn] at hCall; cases hCall
            · obtain ⟨N, hNOom⟩ := hOom tail
              exact ⟨N, _, "unreachable", hNOom N (Nat.le_refl _), hCut, (store.allocating.oom rel).2⟩
        · simp only [hTC, ↓reduceIte] at hCall; cases hCall
          rcases hExh with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq

/-- Convert `LinkerNatAddSubAlloc.NatOpOutcome` (when `(naturalLimbs val).length < 536870908`)
directly into the 3-arm conclusion of `posRawAlloc_step_operates`! -/
private theorem natOpOutcome_to_posRawArm {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {g fnIdx : Nat}
    {a : Store Host} {b : Store Unit} {ws wp : Word32} {val : Nat}
    (hLimbsCap : (naturalLimbs val).length < 536870908)
    (hOut : NatOpOutcome n R view full g a b val
      (fun bOut wOut =>
        ∀ tail, Wasm.TerminatesWith {} n fnIdx b
          ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
          (fun st' vs => st' = bOut ∧ vs = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∀ tail, ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n fnIdx b
          ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable")) :
    (∃ (hFits : val ≤ maxImmediatePayload),
      ∀ tail, Wasm.TerminatesWith {} n fnIdx b
        ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
        (fun st' vs => st' = b ∧
          vs = .i32 (UInt32.ofNat (Word32.encodeImmediate val hFits).value) :: tail)) ∨
    (maxImmediatePayload < val ∧
      (naturalLimbs val).length < UInt32.size ∧
      align8 (headerBytes + naturalLimbBytes * (naturalLimbs val).length) < UInt32.size ∧
      ((∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit),
          allocateIn (allocateNatural · val) a.host.runtime.heap.released a.host.runtime.heap =
            .ok (s', rest, addr) ∧
          R (setHeap (clearFailure a) s' rest) b' ∧
          ∀ tail, Wasm.TerminatesWith {} n fnIdx b
            ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
            (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat addr.value) :: tail)) ∨
       (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs val).length)) = none ∧
          (UInt32.size ≤ a.host.runtime.heap.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs val).length) ∨
            b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs val).length)) ∧
              b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs val).length))) ∧
          ∀ tail, ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n fnIdx b
              ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable"))) := by
  have hU32 : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hLimbsLt : (naturalLimbs val).length < UInt32.size := by rw [hU32]; omega
  have hAllocLt : align8 (headerBytes + naturalLimbBytes * (naturalLimbs val).length) < UInt32.size := by
    unfold align8; rw [hB, hL, hU32]; omega
  cases hOut with
  | immediate hFits hRun => exact .inl ⟨hFits, hRun⟩
  | allocated hLarge s' rest addr b' hAllocIn hRel' hRun =>
    exact .inr ⟨hLarge, hLimbsLt, hAllocLt, .inl ⟨s', rest, addr, b', hAllocIn, hRel', hRun⟩⟩
  | oom hLarge hNoRoom _ _ hTrap =>
    rcases hNoRoom with hBig | ⟨hTake, hOomCond⟩
    · omega
    · exact .inr ⟨hLarge, hLimbsLt, hAllocLt, .inr ⟨hTake, hOomCond, hTrap⟩⟩

/-- Limb-count upper bound for `p + 1` and `p - 1` from any live `NaturalRep t wp p`:
`(naturalLimbs p).length ≤ 536870780`, so both `p + 1` and `p - 1` have `< 536870908` limbs! -/
private theorem naturalRep_limbCount_le_bound {t : MemoryState} {mem : Wasm.Mem} {wp : Word32} {p : Nat}
    (hRel : ResidentMemoryRel t mem) (hRep : NaturalRep t wp p) :
    (naturalLimbs p).length ≤ 536870780 := by
  cases hRep with
  | immediate hFits _ =>
    have hLt64 : p < UInt64.size := by unfold maxImmediatePayload at hFits; exact Nat.lt_of_le_of_lt hFits (by decide)
    have : (naturalLimbs p).length = 1 := by rw [naturalLimbs]; simp [hLt64]
    omega
  | heap hdr hAdm =>
    have hAlloc := hAdm.allocationBytes
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts t wp hdr hAdm.headerRead
    have hSize : t.memory.size ≤ UInt32.size := hRel.size_le
    have hEnd := hFacts.2.2.2.2.2
    have hBase := hAdm.addressBase
    have hU32 : UInt32.size = 4294967296 := rfl
    have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
    have hHB : heapBase = 1024 := rfl
    rw [hAlloc, hB, hL] at hEnd
    rw [hU32] at hSize; rw [hHB] at hBase
    omega

/-- Limb count of `p + 1` is at most `(naturalLimbs p).length + 1`. -/
private theorem naturalLimbs_succ_length_le (p : Nat) :
    (naturalLimbs (p + 1)).length ≤ (naturalLimbs p).length + 1 := by
  have hLimbBound : ∀ n, n < (2 ^ 64) ^ (naturalLimbs n).length := by
    intro n
    have hVal := naturalLimbs_value n
    have hLt : ∀ xs : List UInt64, naturalLimbsValue xs < (2 ^ 64) ^ xs.length := by
      intro xs; induction xs with
      | nil => simp [naturalLimbsValue]
      | cons x xs ih =>
        simp only [naturalLimbsValue, List.length_cons]
        have hU64 : UInt64.size = 2 ^ 64 := rfl
        have hx : x.toNat < 2 ^ 64 := x.toNat_lt
        rw [hU64]
        calc x.toNat + 2 ^ 64 * naturalLimbsValue xs
            < 2 ^ 64 + 2 ^ 64 * naturalLimbsValue xs := Nat.add_lt_add_right hx _
          _ = 2 ^ 64 * (1 + naturalLimbsValue xs) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 2 ^ 64 * (2 ^ 64) ^ xs.length := Nat.mul_le_mul_left _ (by omega)
          _ = (2 ^ 64) ^ (xs.length + 1) := (pow_succ' _ _).symm
    calc n = naturalLimbsValue (naturalLimbs n) := hVal.symm
      _ < (2 ^ 64) ^ (naturalLimbs n).length := hLt (naturalLimbs n)
  have hLenLe : ∀ m k, 1 ≤ k → m < (2 ^ 64) ^ k → (naturalLimbs m).length ≤ k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk hLt
      by_cases hSmall : m < UInt64.size
      · rw [naturalLimbs]; simp [hSmall]; exact hk
      · have hGe : UInt64.size ≤ m := Nat.le_of_not_lt hSmall
        have hU64 : UInt64.size = 2 ^ 64 := rfl
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => rw [pow_one, ← hU64] at hLt; omega
          | succ k'' =>
            have hDivLt : m / UInt64.size < m := Nat.div_lt_self (by rw [hU64] at hGe; omega) (by decide)
            have hDivBnd : m / UInt64.size < (2 ^ 64) ^ (k'' + 1) := by
              rw [hU64]; rw [pow_succ'] at hLt; exact Nat.div_lt_of_lt_mul hLt
            have hRec := ih (m / UInt64.size) hDivLt (k'' + 1) (by omega) hDivBnd
            conv_lhs => rw [naturalLimbs]
            simp only [hSmall, ↓reduceDIte, List.length_cons]
            omega
  have hP := hLimbBound p
  have hPos : 1 ≤ (naturalLimbs p).length := by unfold naturalLimbs; split <;> simp
  have hSuccLt : p + 1 < (2 ^ 64) ^ ((naturalLimbs p).length + 1) := by
    rw [pow_succ']
    have hPowPos : 1 ≤ (2 ^ 64) ^ (naturalLimbs p).length := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 * (2 ^ 64) ^ (naturalLimbs p).length ≤ 2 ^ 64 * (2 ^ 64) ^ (naturalLimbs p).length :=
      Nat.mul_le_mul_right _ (by decide)
    omega
  exact hLenLe (p + 1) ((naturalLimbs p).length + 1) (by omega) hSuccLt

/-- Limb count of `p - 1` is at most `(naturalLimbs p).length`. -/
private theorem naturalLimbs_pred_length_le (p : Nat) :
    (naturalLimbs (p - 1)).length ≤ (naturalLimbs p).length := by
  have hMono : ∀ a b, a ≤ b → (naturalLimbs a).length ≤ (naturalLimbs b).length := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro b hLe
      by_cases hA : a < UInt64.size
      · have hLen1 : (naturalLimbs a).length = 1 := by rw [naturalLimbs]; simp [hA]
        have hPosB : 1 ≤ (naturalLimbs b).length := by unfold naturalLimbs; split <;> simp
        omega
      · have hB : ¬ (b < UInt64.size) := by omega
        have hDivLt : a / UInt64.size < a := Nat.div_lt_self (by have : UInt64.size = 2 ^ 64 := rfl; omega) (by decide)
        have hRec := ih (a / UInt64.size) hDivLt (b / UInt64.size) (Nat.div_le_div_right hLe)
        have hLA : (naturalLimbs a).length = (naturalLimbs (a / UInt64.size)).length + 1 := by
          conv_lhs => rw [naturalLimbs]
          simp [hA]
        have hLB : (naturalLimbs b).length = (naturalLimbs (b / UInt64.size)).length + 1 := by
          conv_lhs => rw [naturalLimbs]
          simp [hB]
        omega
  exact hMono (p - 1) p (Nat.sub_le p 1)

end SharedAllocOps

/-! ## Section 4: `String.Pos.Raw.next` (`nextOperates` and `nextEntry`) -/

section NextEntry

/-- Decode `NatAddInstalled`, `BigPosCallees`, and the `ResidentString.{validate, expectedAllocation,
byteLength, utf8Width, makeNatural32, next}` helpers for `String.Pos.Raw.next`! -/
private theorem decode_next_suite {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (hComp : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (hStart : Linker.HeapStart art.linked g)
    (hKept : Kept art.linked.functions (posRawAllocGroup ``String.Pos.Raw.next))
    (hHead : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawNextFunction.name) :
    ∃ (natAdd : NatAddInstalled art.linked (translated art.linked rows) g)
      (_ : BigPosCallees art.linked (translated art.linked rows))
      (valStrIdx expIdx lenIdx wIdx mkNatIdx nextIdx : Nat)
      (gValStr gExp gLen gW gMkNat gNext : Wasm.Function),
      FirTalos.callIndex? art.linked (.declaration (ResidentBigNumeric.externalName `Nat.add)) = some natAdd.natAddIdx ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.validateName) = some valStrIdx ∧
      FirTalos.function art.linked ResidentString.validateFunction = .ok gValStr ∧
      (translated art.linked rows).funcs[valStrIdx]? = some gValStr ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
      FirTalos.function art.linked ResidentString.expectedAllocationFunction = .ok gExp ∧
      (translated art.linked rows).funcs[expIdx]? = some gExp ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.byteLengthName) = some lenIdx ∧
      FirTalos.function art.linked ResidentString.byteLengthFunction = .ok gLen ∧
      (translated art.linked rows).funcs[lenIdx]? = some gLen ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.utf8WidthName) = some wIdx ∧
      FirTalos.function art.linked ResidentString.utf8WidthFunction = .ok gW ∧
      (translated art.linked rows).funcs[wIdx]? = some gW ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.makeNatural32Name) = some mkNatIdx ∧
      FirTalos.function art.linked ResidentString.makeNatural32Function = .ok gMkNat ∧
      (translated art.linked rows).funcs[mkNatIdx]? = some gMkNat ∧
      FirTalos.callIndex? art.linked (.declaration (ResidentString.externalName `String.Internal.next)) = some nextIdx ∧
      FirTalos.function art.linked ResidentString.nextFunction = .ok gNext ∧
      (translated art.linked rows).funcs[nextIdx]? = some gNext := by
  set linked := art.linked
  set grp := posRawAllocGroup ``String.Pos.Raw.next
  have step : ∀ {u : FwFunction} (v : FwFunction), v ∈ grp →
      (∃ k ∈ linked.functions, Same u k) →
      .declaration v.name ∈ FirTalos.Renaming.callees u.body →
      ∃ k ∈ linked.functions, Same v k := by
    intro u v hv ⟨k, hk, hSame⟩ hCal
    have hMemV := callee_mem_of_valid d.valid d.closed hk (hSame.body ▸ hCal)
    exact kept_has_member hKept hv hMemV
  have memN : ∀ f, f ∈ posRawAllocNumHelpers → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  have memB : ∀ f, f ∈ posRawAllocBigHelpers → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  have memS : ∀ f, f ∈ nextStrDeps → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  -- Reachability from `rawNextFunction`
  have hRawNextS := kept_has_member hKept (memS _ (by simp [nextStrDeps])) hHead
  have hNextS := step ResidentString.nextFunction (memS _ (by simp [nextStrDeps])) hRawNextS
    (by simp [ResidentString.rawNextFunction, ResidentString.nextFunction, FirTalos.Renaming.callees])
  have hNextCallees : FirTalos.Renaming.callees ResidentString.nextFunction.body = [
      ResidentString.validateName,
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName,
      ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName,
      ResidentString.byteLengthName,
      ResidentBigNumeric.externalName `Nat.add,
      ResidentString.utf8WidthName,
      ResidentString.makeNatural32Name,
      ResidentBigNumeric.externalName `Nat.add].map CallTarget.declaration := by
    simp only [ResidentString.nextFunction, bigNatExtName_add]
    exact declTargets_eq_of_beq (by decide +kernel)
  have hValStrS := step ResidentString.validateFunction (memS _ (by simp [nextStrDeps])) hNextS
    (by rw [hNextCallees]; simp [ResidentString.validateFunction])
  have hLenS := step ResidentString.byteLengthFunction (memS _ (by simp [nextStrDeps])) hNextS
    (by rw [hNextCallees]; simp [ResidentString.byteLengthFunction])
  have hWS := step ResidentString.utf8WidthFunction (memS _ (by simp [nextStrDeps])) hNextS
    (by rw [hNextCallees]; simp [ResidentString.utf8WidthFunction])
  have hMkNat32S := step ResidentString.makeNatural32Function (memS _ (by simp [nextStrDeps])) hNextS
    (by rw [hNextCallees]; simp [ResidentString.makeNatural32Function])
  have hNLoS := step ResidentNumeric.naturalLowFunction (memN _ (by simp [posRawAllocNumHelpers])) hNextS
    (by rw [hNextCallees]; simp [ResidentNumeric.naturalLowFunction])
  have hNHiS := step ResidentNumeric.naturalHighFunction (memN _ (by simp [posRawAllocNumHelpers])) hNextS
    (by rw [hNextCallees]; simp [ResidentNumeric.naturalHighFunction])
  have hBVNS := step ResidentBigNumeric.validateNaturalFunction (memB _ (by simp [posRawAllocBigHelpers])) hNextS
    (by rw [hNextCallees]; simp [ResidentBigNumeric.validateNaturalFunction])
  have hBNatCntS := step ResidentBigNumeric.naturalCountFunction (memB _ (by simp [posRawAllocBigHelpers])) hNextS
    (by rw [hNextCallees]; simp [ResidentBigNumeric.naturalCountFunction])
  have hNatAddS := step ResidentBigNumeric.natAddFunction (memB _ (by simp [posRawAllocBigHelpers])) hNextS
    (by rw [hNextCallees]; simp [ResidentBigNumeric.natAddFunction])
  have hNatSumS := step ResidentNumeric.naturalSumFunction (memN _ (by simp [posRawAllocNumHelpers])) hNatAddS
    (by decide +kernel)
  have hMagCntS := step ResidentBigNumeric.magnitudeCountFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatAddS
    (by decide +kernel)
  have hMagLoS := step ResidentBigNumeric.magnitudeLowFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatAddS
    (by decide +kernel)
  have hMagHiS := step ResidentBigNumeric.magnitudeHighFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatAddS
    (by decide +kernel)
  have hBigAllocS := step ResidentBigNumeric.allocateFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatAddS
    (by decide +kernel)
  have hSumCarryS := step ResidentBigNumeric.sumCarryFromFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatAddS
    (by decide +kernel)
  have hWriteSumS := step ResidentBigNumeric.writeSumFromFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatAddS
    (by decide +kernel)
  -- Signatures needed to validate `ResidentString.nextFunction`
  have sigOf : ∀ {f : FwFunction}, (∃ k ∈ linked.functions, Same f k) →
      linked.callSignature? (.declaration f.name) = some f.signature :=
    fun ⟨_, hk, hs⟩ => callSignature?_of_closed_same d.valid d.closed hk hs
  have hValStrSig : linked.callSignature? (.declaration ResidentString.validateName) =
      some ResidentString.validateFunction.signature := sigOf hValStrS
  have hBVNSig : linked.callSignature? (.declaration ResidentBigNumeric.validateNaturalName) =
      some ResidentBigNumeric.validateNaturalFunction.signature := sigOf hBVNS
  have hBNatCntSig : linked.callSignature? (.declaration ResidentBigNumeric.naturalCountName) =
      some ResidentBigNumeric.naturalCountFunction.signature := sigOf hBNatCntS
  have hNLoSig : linked.callSignature? (.declaration ResidentNumeric.naturalLowName) =
      some ResidentNumeric.naturalLowFunction.signature := sigOf hNLoS
  have hNHiSig : linked.callSignature? (.declaration ResidentNumeric.naturalHighName) =
      some ResidentNumeric.naturalHighFunction.signature := sigOf hNHiS
  have hLenSig : linked.callSignature? (.declaration ResidentString.byteLengthName) =
      some ResidentString.byteLengthFunction.signature := sigOf hLenS
  have hWSig : linked.callSignature? (.declaration ResidentString.utf8WidthName) =
      some ResidentString.utf8WidthFunction.signature := sigOf hWS
  have hMkNatSig : linked.callSignature? (.declaration ResidentString.makeNatural32Name) =
      some ResidentString.makeNatural32Function.signature := sigOf hMkNat32S
  have hNatAddSig : linked.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.add)) =
      some ResidentBigNumeric.natAddFunction.signature := sigOf hNatAddS
  -- Decode shared big-numeric + string core
  obtain ⟨big, pos, valStrIdx, expIdx, lenIdx, mkNatIdx, gValStr, gExp, gLen, gMkNat,
      hValStrCall, hValStrAd, hValStrRow, hExpCall, hExpAd, hExpRow,
      hLenCall, hLenAd, hLenRow, hMkNatCall, hMkNatAd, hMkNatRow⟩ :=
    decode_bigCore_suite (.inl rfl) hComp d hStart hKept
      hValStrS hLenS hMkNat32S hNLoS hNHiS hBVNS hBNatCntS hMagCntS hMagLoS hMagHiS hBigAllocS
  -- Decode `Nat.add`-specific helpers (keeping `Same` directly!)
  obtain ⟨natSumIdx, gNatSum, hSumCall, hSumAd, hSumRow⟩ := decoded_helper_of_kept d hNatSumS (.inl rfl)
  obtain ⟨kSC, hkSC, hSCSame⟩ := hSumCarryS
  obtain ⟨scIdx, gSC, hSCCall, _, hSCAd, hSCRow⟩ := decoded_func_of_mem d hkSC
  rw [hSCSame.name] at hSCCall
  obtain ⟨kWS, hkWS, hWSSame⟩ := hWriteSumS
  obtain ⟨wsIdx, gWS, hWSCall, _, hWSAd, hWSRow⟩ := decoded_func_of_mem d hkWS
  rw [hWSSame.name] at hWSCall
  obtain ⟨kAdd, hkAdd, hAddSame⟩ := hNatAddS
  obtain ⟨addIdx, gAdd, hAddCall, _, hAddAd, hAddRow⟩ := decoded_func_of_mem d hkAdd
  rw [hAddSame.name] at hAddCall
  let natAdd : NatAddInstalled linked (translated linked rows) g := {
    big := big,
    natSumIdx := natSumIdx, sumCarryIdx := scIdx, writeSumIdx := wsIdx, natAddIdx := addIdx,
    natSumFn := gNatSum, sumCarryActual := kSC, sumCarryFn := gSC,
    writeSumActual := kWS, writeSumFn := gWS, natAddActual := kAdd, natAddFn := gAdd,
    natSumCall := hSumCall, sumCarryCall := hSCCall, writeSumCall := hWSCall,
    natSumAdapted := hSumAd, natSumFound := hSumRow,
    sumCarrySame := hSCSame, sumCarryAdapted := hSCAd, sumCarryFound := hSCRow,
    writeSumSame := hWSSame, writeSumAdapted := hWSAd, writeSumFound := hWSRow,
    natAddSame := hAddSame, natAddAdapted := hAddAd, natAddFound := hAddRow }
  -- Decode `utf8Width` and `nextFunction`
  obtain ⟨wIdx, gW, hWStrCall, hWStrAd, hWStrRow⟩ := decoded_helper_of_kept d hWS (.inr (.inl rfl))
  obtain ⟨nextIdx, gNext, hNextCall, hNextAd, hNextRow⟩ :=
    decoded_helper_of_kept d hNextS (.inr (.inr (checkInstructions_of_stub d.hasMemory
      (posRawAllocGroup_still (.inl rfl) _ (memS _ (by simp [nextStrDeps])))
      (fun t ht => by
        rw [hNextCallees] at ht
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hValStrSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hBVNSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hBNatCntSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hNLoSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hNHiSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hLenSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hNatAddSig, bigNatExtName_add]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hWSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hMkNatSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hNatAddSig, bigNatExtName_add]; exact optSig_eq_of_beq (by decide +kernel))
      (by simp only [ResidentString.nextFunction, bigNatExtName_add]; decide +kernel))))
  exact ⟨natAdd, pos, valStrIdx, expIdx, lenIdx, wIdx, mkNatIdx, nextIdx,
    gValStr, gExp, gLen, gW, gMkNat, gNext,
    hAddCall, hValStrCall, hValStrAd, hValStrRow, hExpCall, hExpAd, hExpRow,
    hLenCall, hLenAd, hLenRow, hWStrCall, hWStrAd, hWStrRow,
    hMkNatCall, hMkNatAd, hMkNatRow, hNextCall, hNextAd, hNextRow⟩

/-- OOM trap propagation through `ResidentString.nextFunction` (mirror of `next_general_runs`). -/
private theorem next_oom_runs {sm : FwModule} {n : Wasm.Module}
    {idx valStrIdx lenIdx wIdx mkNatIdx natAddIdx expIdx g : Nat}
    {gf gValStr gLen gW gExp : Wasm.Function}
    {t : MemoryState} {b : Wasm.Store Unit} {ws wp : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hWCall : FirTalos.callIndex? sm (.declaration ResidentString.utf8WidthName) = some wIdx)
    (hMkNatCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mkNatIdx)
    (hAddCall : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.add)) = some natAddIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.nextFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hWA : FirTalos.function sm ResidentString.utf8WidthFunction = .ok gW)
    (hWF : n.funcs[wIdx]? = some gW)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hRep : NaturalRep t wp p)
    (hInBounds : p < s.utf8ByteSize →
      ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n mkNatIdx b [.i32 (UInt32.ofNat (String.Pos.Raw.next s ⟨p⟩).byteIdx)] {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable")
    (hOutBounds : s.utf8ByteSize ≤ p →
      ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n natAddIdx b [.i32 3, .i32 (UInt32.ofNat wp.value)] {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 6 7 ++
      [.localGet 0, .call lenIdx, .localSet 5,
       .localGet 7, .iff 0 0
         [.localGet 1, .const 3, .call natAddIdx, .ret]
         [.localGet 6, .localGet 5, .ltU, .iff 0 0
           [.localGet 0, .localGet 6, .add, .load8U (UInt32.ofNat headerBytes),
             .call wIdx, .localSet 8,
             .localGet 6, .localGet 8, .add, .call mkNatIdx, .ret]
           [.localGet 1, .const 3, .call natAddIdx, .ret]]] ++
      FirTalos.functionTerminal sm ResidentString.nextFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.utf8WidthName, wIdx),
      (ResidentString.makeNatural32Name, mkNatIdx),
      (ResidentBigNumeric.externalName `Nat.add, natAddIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hWCall, hMkNatCall, hAddCall])
      (by simp only [ResidentString.nextFunction, bigNatExtName_add]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.nextFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  refine traps_of_wp (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFound) ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hRep) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  refine wp_loadPositionParts pos hClosed hMem hRep (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro lowV highV hHighZ hHighNzImp
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 6 - 2 = 4 by decide, show 7 - 2 = 5 by decide,
    show 0 < 2 by decide, ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil,
    show ¬ (5 < 2) by decide, show 5 < 2 + 7 by decide, show 5 - 2 = 3 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 7 by decide, show 7 - 2 = 5 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hHighNz : highV ≠ 0
  · rw [ite_eq_left hHighNz]
    have hGeU32 : UInt32.size ≤ p := hHighNzImp hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact wp_call_trap (hOutBounds (Nat.le_of_lt (Nat.lt_of_lt_of_le hLenLt hGeU32))) rfl
  · push Not at hHighNz
    rw [ite_eq_right (by simp [hHighNz])]
    obtain ⟨hPLtU32, hLowEq, _⟩ := hHighZ hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (5 < 2) by decide, show 5 < 2 + 7 by decide, show 5 - 2 = 3 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 7 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, hLowEq, Wasm.wp_ltU_cons]
    by_cases hPLtLen : p < s.utf8ByteSize
    · have hU32Lt : UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hPLtLen
      simp only [hU32Lt, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      have hWToNat : (UInt32.ofNat ws.value).toNat = ws.value :=
        UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws.isLt)
      have hByteInPages : ¬ (b.mem.pages * 65536 < (UInt32.ofNat p + UInt32.ofNat ws.value).toNat +
          (UInt32.ofNat headerBytes).toNat + 1) := by
        have hEnd := hSH.inPages; have hAllocGe := hSH.allocGe; have hInAddr := hSH.inAddrSpace
        have hAlignGe : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
          unfold align8; omega
        have hSumToNat : (UInt32.ofNat p + UInt32.ofNat ws.value).toNat = p + ws.value := by
          rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hWToNat] at hInAddr; omega)]
        rw [hSumToNat, show (UInt32.ofNat headerBytes).toNat = headerBytes from rfl]
        rw [hWToNat] at hEnd; unfold wasmPageBytes at hEnd; omega
      have hAddrNat : (UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes).toNat =
          ws.value + headerBytes + p := by
        have hAllocGe := hSH.allocGe; have hInAddr := hSH.inAddrSpace
        have hAlignGe : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
          unfold align8; omega
        rw [← UInt32.ofNat_add, ← UInt32.ofNat_add,
          UInt32.toNat_ofNat_of_lt' (by rw [hWToNat] at hInAddr; omega)]
        omega
      have hReadByte : b.mem.read8 (UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) =
          s.toByteArray.data[p] := by
        unfold Wasm.Mem.read8; rw [hAddrNat, ← hWToNat]; exact hSH.byteAt p hPLtLen
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_add_cons, Wasm.wp_load8U_cons,
        List.length_cons, List.length_nil, show 0 < 2 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 7 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hByteInPages, hReadByte]
      refine Wasm.wp_call_tw (utf8Width_runs hClosed hWA hWF (byte := s.toByteArray.data[p])) ?_
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_add_cons, List.length_cons, List.length_nil,
        show ¬ (6 < 2) by decide, show 6 < 2 + 7 by decide, show 6 - 2 = 4 by decide,
        show ¬ (8 < 2) by decide, show 8 < 2 + 7 by decide, show 8 - 2 = 6 by decide, ↓reduceIte,
        List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hSumEq : UInt32.ofNat (wasmUtf8Width s.toByteArray.data[p]) + UInt32.ofNat p =
          UInt32.ofNat (String.Pos.Raw.next s ⟨p⟩).byteIdx := by
        rw [← UInt32.ofNat_add, Nat.add_comm, ← wasmRawNext_eq_next s ⟨p⟩]
        unfold wasmRawNext; dsimp only
        have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := by
          rw [Array.length_toList]; exact String.size_toByteArray
        rw [stringUtf8Bytes_eq_toByteArray, ite_eq_left (by omega)]
        have hGetD : s.toByteArray.data.toList.getD p 0 = s.toByteArray.data[p] := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : p < s.toByteArray.data.toList.length)]
        rw [hGetD]
      rw [hSumEq]
      exact wp_call_trap (hInBounds hPLtLen) rfl
    · have hNotU32Lt : ¬ (UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hPLtLen
      simp only [hNotU32Lt, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      exact wp_call_trap (hOutBounds (Nat.le_of_not_lt hPLtLen)) rfl

/-- OOM trap propagation through `ResidentString.rawNextFunction`. -/
private theorem rawNext_oom_of_next {sm : FwModule} {n : Wasm.Module}
    {idx nextIdx g : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {ws wp : Word32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hNextCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.next)) = some nextIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawNextFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hNextOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n nextIdx b [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .call nextIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.rawNextFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.next, nextIdx)] hAdapt
      (by simp [hNextCall])
      (by simp only [ResidentString.rawNextFunction, stringExtName_internalNext]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawNextFunction]
  have hLoc : gf.locals = [] := by rw [hSig.2.1]; rfl
  refine traps_of_wp (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFound) ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  exact wp_call_trap hNextOom rfl

/-- `Operates` for `String.Pos.Raw.next` over `tableHostIn` and `Mode` (covering all canonical `Nat`
positions — immediate, 1-limb, and arbitrary multi-limb `≥ 2^64` — across reuse, bump, and OOM)! -/
private theorem nextOperates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ NextTyped m n)
      (posRawAllocMakeFor ``String.Pos.Raw.next) (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have hNm : nm = ``String.Pos.Raw.next := typed.1
  subst hNm
  have key : row.key = .external ``String.Pos.Raw.next := by
    have eq' : targetOf art.source row = .declaration ``String.Pos.Raw.next := eq
    unfold targetOf at eq'
    split at eq'
    · next k => cases eq'; exact k
    · cases eq'
  have teq : t = .declaration ``String.Pos.Raw.next := eq
  rw [teq] at made
  obtain ⟨_, _, call, rfl⟩ := made
  have hSrcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨fnIdx, rfl, hIdx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base hSrcAt key hit call
  obtain ⟨kRaw, actualFn, hAtIdx, hMemK, hEqK, hAdaptK, hFnRow⟩ :=
    decoded_func_of_callIndex site.bytes hIdx
  have hKept : Kept art.linked.functions (posRawAllocGroup ``String.Pos.Raw.next) := by
    intro u hu present
    obtain ⟨h', hMem', hMv⟩ := moved u hu present
    exact ⟨h', hMem', moved_same_of_still hMv (posRawAllocGroup_still (.inl rfl) u hu)⟩
  have hRawNextName : (posRawHelper ``String.Pos.Raw.next).name = ResidentString.rawNextFunction.name := by
    have h1 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.isValid := by decide
    simp [posRawHelper, h1, h2]
  have hHeadPresent : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawNextFunction.name :=
    ⟨kRaw, hMemK, hEqK.trans hRawNextName⟩
  have hRawNextMem : ResidentString.rawNextFunction ∈ posRawAllocGroup ``String.Pos.Raw.next := by
    simp [posRawAllocGroup, nextStrDeps]
  obtain ⟨kRaw', hMemK', hSameRaw'⟩ := kept_has_member hKept hRawNextMem hHeadPresent
  obtain ⟨_, hAtIdx', hSameRaw⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed
    hMemK' hSameRaw' (by rw [← hRawNextName]; exact hIdx)
  cases Option.some.inj (hAtIdx.symm.trans hAtIdx')
  have hRawNextAd : FirTalos.function art.linked ResidentString.rawNextFunction = .ok actualFn :=
    function_of_same_last_ret site.bytes.valid hMemK hSameRaw hAdaptK rfl
  obtain ⟨natAdd, pos, valStrIdx, expIdx, lenIdx, wIdx, mkNatIdx, nextIdx,
    gValStr, gExp, gLen, gW, gMkNat, gNext,
    hNatAddCall, hValStrCall, hValStrAd, hValStrRow, hExpCall, hExpAd, hExpRow,
    hLenCall, hLenAd, hLenRow, hWStrCall, hWStrAd, hWStrRow,
    hMkNatCall, hMkNatAd, hMkNatRow, hNextCall, hNextAd, hNextRow⟩ :=
    decode_next_suite site.compiled site.bytes site.frontier hKept hHeadPresent
  have hClosed := natAdd.big.closed
  have hMem32 := natAdd.big.memory32
  refine posRawAlloc_step_operates (stepFn := fun str posVal => (String.Pos.Raw.next str ⟨posVal⟩).byteIdx)
    site orig at_ key (by decide) rfl rfl (fun str posVal c2 hRead => by
      have hReadS : Leaf.read (α := String) (.leaf (.string str)) = some str := rfl
      simp [scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
        word64Table, usizeTable, stringTable, fn2, fn2?, hReadS, hRead, Leaf.give])
    typed.2 hFnRow store mode ?_
  intro a b rel t ws wp str posVal hResMem hStrAt hRep hLiveP
  have hSizeS : str.toByteArray.data.toList.length = str.utf8ByteSize := by
    rw [Array.length_toList]; exact String.size_toByteArray
  by_cases hIn : posVal < str.utf8ByteSize
  · -- In-bounds (`posVal < str.utf8ByteSize`): next position < `UInt32.size`, via `makeNatural32`!
    set nxt := (String.Pos.Raw.next str ⟨posVal⟩).byteIdx
    have hNxtLt32 : nxt < UInt32.size := by
      obtain ⟨hdrS, hSH⟩ := hStrAt
      have hInAddr := hSH.inAddrSpace
      have hAllocGe := hSH.allocGe
      have hAlignGe : headerBytes + str.utf8ByteSize ≤ align8 (headerBytes + str.utf8ByteSize) := by
        unfold align8; omega
      have hWBase := hSH.live.base
      have hHB : heapBase = 1024 := rfl
      have hB : headerBytes = 32 := rfl
      have hU32 : UInt32.size = 4294967296 := rfl
      have hNxtEq : nxt = posVal + wasmUtf8Width (str.toByteArray.data.toList.getD posVal 0) := by
        dsimp only [nxt]; rw [← wasmRawNext_eq_next str ⟨posVal⟩]
        unfold wasmRawNext; dsimp only
        rw [stringUtf8Bytes_eq_toByteArray, hSizeS, ite_eq_left hIn]
      have hWLe4 : wasmUtf8Width (str.toByteArray.data.toList.getD posVal 0) ≤ 4 := by
        unfold wasmUtf8Width
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
      rw [hU32] at hInAddr ⊢; omega
    have hLimbs1 : (naturalLimbs nxt).length = 1 := by
      rw [naturalLimbs]
      have hLt64 : nxt < UInt64.size := Nat.lt_trans hNxtLt32 (by decide)
      simp [hLt64]
    have hAlign40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs nxt).length) = 40 := by
      rw [hLimbs1]; rfl
    have hMkAt := natAdd.big.core.makeNaturalAt
    rw [hClosed] at hMkAt
    rcases makeNatural32_helperStore_outcome store hClosed hMem32
        natAdd.big.allocCall natAdd.big.allocAdapted natAdd.big.allocFound
        natAdd.big.oneLimbCall natAdd.big.oneLimbAdapted natAdd.big.oneLimbFound
        natAdd.big.core.makeNaturalFound natAdd.big.core.makeNaturalAdapted
        (by simpa using hMkAt)
        hMkNatAd hMkNatRow rel nxt hNxtLt32 with
      ⟨hFits, hMkRun⟩ | ⟨hLarge, hRest⟩
    · refine .inl ⟨hFits, fun tail => rawNext_of_next hClosed hNextCall hRawNextAd hFnRow ?_⟩
      exact next_general_runs pos hClosed hValStrCall hLenCall hWStrCall hMkNatCall hNatAddCall hExpCall
        hNextAd hNextRow hValStrAd hValStrRow hLenAd hLenRow hWStrAd hWStrRow hExpAd hExpRow
        hResMem hStrAt hRep
        (fun _ => tw_mono (hMkRun []) (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, _, rfl, rfl, rfl⟩))
        (fun hGe => (Nat.not_lt_of_ge hGe hIn).elim)
    · refine .inr ⟨hLarge, by rw [hLimbs1]; decide, by rw [hAlign40]; decide, ?_⟩
      rcases hRest with ⟨s', rest, addr, b', hAllocIn, hRel', hMkRun⟩ | ⟨hTake, hOomCond, hMkOom⟩
      · refine .inl ⟨s', rest, addr, b', hAllocIn, hRel', fun tail =>
          rawNext_of_next hClosed hNextCall hRawNextAd hFnRow ?_⟩
        exact next_general_runs pos hClosed hValStrCall hLenCall hWStrCall hMkNatCall hNatAddCall hExpCall
          hNextAd hNextRow hValStrAd hValStrRow hLenAd hLenRow hWStrAd hWStrRow hExpAd hExpRow
          hResMem hStrAt hRep
          (fun _ => tw_mono (hMkRun []) (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, _, rfl, rfl, rfl⟩))
          (fun hGe => (Nat.not_lt_of_ge hGe hIn).elim)
      · rw [hAlign40]
        refine .inr ⟨hTake, hOomCond, fun tail =>
          rawNext_oom_of_next hClosed hNextCall hRawNextAd hFnRow ?_⟩
        exact next_oom_runs pos hClosed hValStrCall hLenCall hWStrCall hMkNatCall hNatAddCall hExpCall
          hNextAd hNextRow hValStrAd hValStrRow hLenAd hLenRow hWStrAd hWStrRow hExpAd hExpRow
          hResMem hStrAt hRep (fun _ => hMkOom []) (fun hGe => (Nat.not_lt_of_ge hGe hIn).elim)
  · -- Out-of-bounds (`str.utf8ByteSize ≤ posVal`): `(next str ⟨posVal⟩).byteIdx = posVal + 1`, via `natAdd_allocating_refines`!
    have hGe : str.utf8ByteSize ≤ posVal := Nat.le_of_not_lt hIn
    have hNxtEq : (String.Pos.Raw.next str ⟨posVal⟩).byteIdx = posVal + 1 := by
      rw [← wasmRawNext_eq_next str ⟨posVal⟩]; unfold wasmRawNext; dsimp only
      rw [stringUtf8Bytes_eq_toByteArray, hSizeS, ite_eq_right hIn]
    rw [hNxtEq]
    have h1Fits : (1 : Nat) ≤ maxImmediatePayload := by decide
    have hRep1 : NaturalRep t (Word32.encodeImmediate 1 h1Fits) 1 := .immediate h1Fits rfl
    have hLive1 : LiveNaturalBlock a.host.runtime.heap (Word32.encodeImmediate 1 h1Fits) 1 := .inl ⟨h1Fits, rfl⟩
    have hGlob : g < b.globals.globals.length := by
      have hFr := (store.allocating.store rel).frontier
      exact (List.getElem?_eq_some_iff.mp hFr).1
    have hOut := natAdd_allocating_refines store.allocating natAdd (tail := []) rel hResMem hRep hRep1
      hLiveP hLive1 hGlob
    have hCapSucc : (naturalLimbs (posVal + 1)).length < 536870908 := by
      have h1 := naturalRep_limbCount_le_bound hResMem hRep
      have h2 := naturalLimbs_succ_length_le posVal
      omega
    have hW1Val : UInt32.ofNat (Word32.encodeImmediate 1 h1Fits).value = (3 : UInt32) := rfl
    rw [hW1Val] at hOut
    refine natOpOutcome_to_posRawArm (V := V) (view := view) (full := full) hCapSucc ?_
    cases hOut with
    | immediate hFits hRun =>
      refine .immediate hFits fun tail => rawNext_of_next hClosed hNextCall hRawNextAd hFnRow ?_
      exact next_general_runs pos hClosed hValStrCall hLenCall hWStrCall hMkNatCall hNatAddCall hExpCall
        hNextAd hNextRow hValStrAd hValStrRow hLenAd hLenRow hWStrAd hWStrRow hExpAd hExpRow
        hResMem hStrAt hRep (fun hLt => (Nat.not_le_of_lt hLt hGe).elim)
        (fun _ => tw_mono hRun (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, _, rfl, rfl, rfl⟩))
    | allocated hLarge s' rest addr b' hAllocIn hRel' hRun =>
      refine .allocated hLarge s' rest addr b' hAllocIn hRel' fun tail =>
        rawNext_of_next hClosed hNextCall hRawNextAd hFnRow ?_
      exact next_general_runs pos hClosed hValStrCall hLenCall hWStrCall hMkNatCall hNatAddCall hExpCall
        hNextAd hNextRow hValStrAd hValStrRow hLenAd hLenRow hWStrAd hWStrRow hExpAd hExpRow
        hResMem hStrAt hRep (fun hLt => (Nat.not_le_of_lt hLt hGe).elim)
        (fun _ => tw_mono hRun (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, _, rfl, rfl, rfl⟩))
    | oom hLarge hNoRoom hFull hView hTrap =>
      refine .oom hLarge hNoRoom hFull hView fun tail =>
        rawNext_oom_of_next hClosed hNextCall hRawNextAd hFnRow ?_
      exact next_oom_runs pos hClosed hValStrCall hLenCall hWStrCall hMkNatCall hNatAddCall hExpCall
        hNextAd hNextRow hValStrAd hValStrRow hLenAd hLenRow hWStrAd hWStrRow hExpAd hExpRow
        hResMem hStrAt hRep (fun hLt => (Nat.not_le_of_lt hLt hGe).elim) (fun _ => hTrap)

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn` for `String.Pos.Raw.next`**
across ALL canonical `Nat` positions (immediate, 1-limb, and arbitrary multi-limb `≥ 2^64`),
covering free-list reuse, bump allocation, and marked OOM in both observing and bounded runs! -/
noncomputable def nextEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ NextTyped m n
  owns t := t = .declaration ``String.Pos.Raw.next
  owned := by rintro m t ⟨n, rfl, h⟩; rw [h.1]
  make := posRawAllocMakeFor ``String.Pos.Raw.next
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro m n ⟨_, eq, h⟩; cases eq; exact allocNames h.toAllocTyped
  ordinary := by rintro m n d attr ⟨_, eq, h⟩ found ext; cases eq; exact allocOrdinary h.toAllocTyped found ext
  free := by
    rintro _ _ _ _ ⟨rfl, _, _, rfl⟩ g mem
    exact posRawAllocGroup_free (.inl rfl) g mem
  falls := by
    rintro _ _ _ _ ⟨_, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact served_next.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact served_next.related p t }
  installed := nextInstalled
  operates := nextOperates

end NextEntry

/-! ## Section 5: `String.Pos.Raw.prev` (`prevOperates` and `prevEntry`) -/

section PrevEntry

/-- Decode `NatSubInstalled`, `BigPosCallees`, and the `ResidentString.{validate, expectedAllocation,
byteLength, isBoundary, makeNatural32, rawPrev}` helpers for `String.Pos.Raw.prev`! -/
private theorem decode_prev_suite {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (hComp : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (hStart : Linker.HeapStart art.linked g)
    (hKept : Kept art.linked.functions (posRawAllocGroup ``String.Pos.Raw.prev))
    (hHead : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawPrevFunction.name) :
    ∃ (natSub : NatSubInstalled art.linked (translated art.linked rows) g)
      (_ : BigPosCallees art.linked (translated art.linked rows))
      (valStrIdx expIdx lenIdx bndIdx mkNatIdx rawPrevIdx : Nat)
      (gValStr gExp gLen gBnd gMkNat gRawPrev : Wasm.Function),
      FirTalos.callIndex? art.linked (.declaration (ResidentBigNumeric.externalName `Nat.sub)) = some natSub.natSubIdx ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.validateName) = some valStrIdx ∧
      FirTalos.function art.linked ResidentString.validateFunction = .ok gValStr ∧
      (translated art.linked rows).funcs[valStrIdx]? = some gValStr ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
      FirTalos.function art.linked ResidentString.expectedAllocationFunction = .ok gExp ∧
      (translated art.linked rows).funcs[expIdx]? = some gExp ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.byteLengthName) = some lenIdx ∧
      FirTalos.function art.linked ResidentString.byteLengthFunction = .ok gLen ∧
      (translated art.linked rows).funcs[lenIdx]? = some gLen ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.isBoundaryName) = some bndIdx ∧
      FirTalos.function art.linked ResidentString.isBoundaryFunction = .ok gBnd ∧
      (translated art.linked rows).funcs[bndIdx]? = some gBnd ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.makeNatural32Name) = some mkNatIdx ∧
      FirTalos.function art.linked ResidentString.makeNatural32Function = .ok gMkNat ∧
      (translated art.linked rows).funcs[mkNatIdx]? = some gMkNat ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.rawPrevFunction.name) = some rawPrevIdx ∧
      FirTalos.function art.linked ResidentString.rawPrevFunction = .ok gRawPrev ∧
      (translated art.linked rows).funcs[rawPrevIdx]? = some gRawPrev := by
  set linked := art.linked
  set grp := posRawAllocGroup ``String.Pos.Raw.prev
  have step : ∀ {u : FwFunction} (v : FwFunction), v ∈ grp →
      (∃ k ∈ linked.functions, Same u k) →
      .declaration v.name ∈ FirTalos.Renaming.callees u.body →
      ∃ k ∈ linked.functions, Same v k := by
    intro u v hv ⟨k, hk, hSame⟩ hCal
    have hMemV := callee_mem_of_valid d.valid d.closed hk (hSame.body ▸ hCal)
    exact kept_has_member hKept hv hMemV
  have memN : ∀ f, f ∈ posRawAllocNumHelpers → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  have memB : ∀ f, f ∈ posRawAllocBigHelpers → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  have memS : ∀ f, f ∈ prevStrDeps → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  -- Reachability from `rawPrevFunction`
  have hRawPrevS := kept_has_member hKept (memS _ (by simp [prevStrDeps])) hHead
  have hPrevCallees : FirTalos.Renaming.callees ResidentString.rawPrevFunction.body = [
      ResidentString.validateName,
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName,
      ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName,
      ResidentBigNumeric.externalName `Nat.sub,
      ResidentString.byteLengthName,
      ResidentString.makeNatural32Name,
      ResidentString.isBoundaryName,
      ResidentString.makeNatural32Name].map CallTarget.declaration := by
    simp only [ResidentString.rawPrevFunction, bigNatExtName_sub]
    exact declTargets_eq_of_beq (by decide +kernel)
  have hValStrS := step ResidentString.validateFunction (memS _ (by simp [prevStrDeps])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentString.validateFunction])
  have hLenS := step ResidentString.byteLengthFunction (memS _ (by simp [prevStrDeps])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentString.byteLengthFunction])
  have hBndS := step ResidentString.isBoundaryFunction (memS _ (by simp [prevStrDeps])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentString.isBoundaryFunction])
  have hMkNat32S := step ResidentString.makeNatural32Function (memS _ (by simp [prevStrDeps])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentString.makeNatural32Function])
  have hNLoS := step ResidentNumeric.naturalLowFunction (memN _ (by simp [posRawAllocNumHelpers])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentNumeric.naturalLowFunction])
  have hNHiS := step ResidentNumeric.naturalHighFunction (memN _ (by simp [posRawAllocNumHelpers])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentNumeric.naturalHighFunction])
  have hBVNS := step ResidentBigNumeric.validateNaturalFunction (memB _ (by simp [posRawAllocBigHelpers])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentBigNumeric.validateNaturalFunction])
  have hBNatCntS := step ResidentBigNumeric.naturalCountFunction (memB _ (by simp [posRawAllocBigHelpers])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentBigNumeric.naturalCountFunction])
  have hNatSubS := step ResidentBigNumeric.natSubFunction (memB _ (by simp [posRawAllocBigHelpers])) hRawPrevS
    (by rw [hPrevCallees]; simp [ResidentBigNumeric.natSubFunction])
  have hMagCntS := step ResidentBigNumeric.magnitudeCountFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatSubS
    (by decide +kernel)
  have hCmpS := step ResidentBigNumeric.compareFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatSubS
    (by decide +kernel)
  have hCmpAtS := step ResidentBigNumeric.compareAtFunction (memB _ (by simp [posRawAllocBigHelpers])) hCmpS
    (by decide +kernel)
  have hDiffScanS := step ResidentBigNumeric.differenceScanFromFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatSubS
    (by decide +kernel)
  have hDiffLoS := step ResidentBigNumeric.differenceLowFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatSubS
    (by decide +kernel)
  have hDiffHiS := step ResidentBigNumeric.differenceHighFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatSubS
    (by decide +kernel)
  have hWriteDiffS := step ResidentBigNumeric.writeDifferenceFromFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatSubS
    (by decide +kernel)
  have hBigAllocS := step ResidentBigNumeric.allocateFunction (memB _ (by simp [posRawAllocBigHelpers])) hNatSubS
    (by decide +kernel)
  have hMagLoS := step ResidentBigNumeric.magnitudeLowFunction (memB _ (by simp [posRawAllocBigHelpers])) hDiffLoS
    (by decide +kernel)
  have hMagHiS := step ResidentBigNumeric.magnitudeHighFunction (memB _ (by simp [posRawAllocBigHelpers])) hDiffHiS
    (by decide +kernel)
  -- Signatures needed to validate `ResidentString.rawPrevFunction`
  have sigOf : ∀ {f : FwFunction}, (∃ k ∈ linked.functions, Same f k) →
      linked.callSignature? (.declaration f.name) = some f.signature :=
    fun ⟨_, hk, hs⟩ => callSignature?_of_closed_same d.valid d.closed hk hs
  have hValStrSig : linked.callSignature? (.declaration ResidentString.validateName) =
      some ResidentString.validateFunction.signature := sigOf hValStrS
  have hBVNSig : linked.callSignature? (.declaration ResidentBigNumeric.validateNaturalName) =
      some ResidentBigNumeric.validateNaturalFunction.signature := sigOf hBVNS
  have hBNatCntSig : linked.callSignature? (.declaration ResidentBigNumeric.naturalCountName) =
      some ResidentBigNumeric.naturalCountFunction.signature := sigOf hBNatCntS
  have hNLoSig : linked.callSignature? (.declaration ResidentNumeric.naturalLowName) =
      some ResidentNumeric.naturalLowFunction.signature := sigOf hNLoS
  have hNHiSig : linked.callSignature? (.declaration ResidentNumeric.naturalHighName) =
      some ResidentNumeric.naturalHighFunction.signature := sigOf hNHiS
  have hLenSig : linked.callSignature? (.declaration ResidentString.byteLengthName) =
      some ResidentString.byteLengthFunction.signature := sigOf hLenS
  have hBndSig : linked.callSignature? (.declaration ResidentString.isBoundaryName) =
      some ResidentString.isBoundaryFunction.signature := sigOf hBndS
  have hMkNatSig : linked.callSignature? (.declaration ResidentString.makeNatural32Name) =
      some ResidentString.makeNatural32Function.signature := sigOf hMkNat32S
  have hNatSubSig : linked.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.sub)) =
      some ResidentBigNumeric.natSubFunction.signature := sigOf hNatSubS
  -- Decode shared big-numeric + string core
  obtain ⟨big, pos, valStrIdx, expIdx, lenIdx, mkNatIdx, gValStr, gExp, gLen, gMkNat,
      hValStrCall, hValStrAd, hValStrRow, hExpCall, hExpAd, hExpRow,
      hLenCall, hLenAd, hLenRow, hMkNatCall, hMkNatAd, hMkNatRow⟩ :=
    decode_bigCore_suite (.inr (.inl rfl)) hComp d hStart hKept
      hValStrS hLenS hMkNat32S hNLoS hNHiS hBVNS hBNatCntS hMagCntS hMagLoS hMagHiS hBigAllocS
  -- Decode `Nat.sub`-specific helpers (keeping `Same` directly!)
  obtain ⟨kCA, hkCA, hCASame⟩ := hCmpAtS
  obtain ⟨caIdx, gCA, hCACall, _, hCAAd, hCARow⟩ := decoded_func_of_mem d hkCA
  rw [hCASame.name] at hCACall
  obtain ⟨kCmp, hkCmp, hCmpSame⟩ := hCmpS
  obtain ⟨cmpIdx, gCmp, hCmpCall, _, hCmpAd, hCmpRow⟩ := decoded_func_of_mem d hkCmp
  rw [hCmpSame.name] at hCmpCall
  obtain ⟨kDS, hkDS, hDSSame⟩ := hDiffScanS
  obtain ⟨dsIdx, gDS, hDSCall, _, hDSAd, hDSRow⟩ := decoded_func_of_mem d hkDS
  rw [hDSSame.name] at hDSCall
  obtain ⟨kDL, hkDL, hDLSame⟩ := hDiffLoS
  obtain ⟨dlIdx, gDL, hDLCall, _, hDLAd, hDLRow⟩ := decoded_func_of_mem d hkDL
  rw [hDLSame.name] at hDLCall
  obtain ⟨kDH, hkDH, hDHSame⟩ := hDiffHiS
  obtain ⟨dhIdx, gDH, hDHCall, _, hDHAd, hDHRow⟩ := decoded_func_of_mem d hkDH
  rw [hDHSame.name] at hDHCall
  obtain ⟨kWD, hkWD, hWDSame⟩ := hWriteDiffS
  obtain ⟨wdIdx, gWD, hWDCall, _, hWDAd, hWDRow⟩ := decoded_func_of_mem d hkWD
  rw [hWDSame.name] at hWDCall
  obtain ⟨kSub, hkSub, hSubSame⟩ := hNatSubS
  obtain ⟨subIdx, gSub, hSubCall, _, hSubAd, hSubRow⟩ := decoded_func_of_mem d hkSub
  rw [hSubSame.name] at hSubCall
  let natSub : NatSubInstalled linked (translated linked rows) g := {
    big := big,
    cmpAtIdx := caIdx, cmpIdx := cmpIdx, diffScanIdx := dsIdx,
    diffLowIdx := dlIdx, diffHighIdx := dhIdx, writeDiffIdx := wdIdx, natSubIdx := subIdx,
    cmpAtActual := kCA, cmpAtFn := gCA, cmpActual := kCmp, cmpFn := gCmp,
    diffScanActual := kDS, diffScanFn := gDS, diffLowActual := kDL, diffLowFn := gDL,
    diffHighActual := kDH, diffHighFn := gDH, writeDiffActual := kWD, writeDiffFn := gWD,
    natSubActual := kSub, natSubFn := gSub,
    cmpAtCall := hCACall, cmpCall := hCmpCall, diffScanCall := hDSCall,
    diffLowCall := hDLCall, diffHighCall := hDHCall, writeDiffCall := hWDCall,
    cmpAtSame := hCASame, cmpAtAdapted := hCAAd, cmpAtFound := hCARow,
    cmpSame := hCmpSame, cmpAdapted := hCmpAd, cmpFound := hCmpRow,
    diffScanSame := hDSSame, diffScanAdapted := hDSAd, diffScanFound := hDSRow,
    diffLowSame := hDLSame, diffLowAdapted := hDLAd, diffLowFound := hDLRow,
    diffHighSame := hDHSame, diffHighAdapted := hDHAd, diffHighFound := hDHRow,
    writeDiffSame := hWDSame, writeDiffAdapted := hWDAd, writeDiffFound := hWDRow,
    natSubSame := hSubSame, natSubAdapted := hSubAd, natSubFound := hSubRow }
  -- Decode `isBoundary` and `rawPrevFunction`
  obtain ⟨bndIdx, gBnd, hBndCall, hBndAd, hBndRow⟩ := decoded_helper_of_kept d hBndS (.inr (.inl rfl))
  obtain ⟨rawPrevIdx, gRawPrev, hRawPrevCall, hRawPrevAd, hRawPrevRow⟩ :=
    decoded_helper_of_kept d hRawPrevS (.inr (.inr (checkInstructions_of_stub d.hasMemory
      (posRawAllocGroup_still (.inr (.inl rfl)) _ (memS _ (by simp [prevStrDeps])))
      (fun t ht => by
        rw [hPrevCallees] at ht
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hValStrSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hBVNSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hBNatCntSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hNLoSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hNHiSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hNatSubSig, bigNatExtName_sub]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hLenSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hMkNatSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hBndSig]; exact optSig_eq_of_beq (by decide +kernel)
        · rw [hMkNatSig]; exact optSig_eq_of_beq (by decide +kernel))
      (by simp only [ResidentString.rawPrevFunction, bigNatExtName_sub]; decide +kernel))))
  exact ⟨natSub, pos, valStrIdx, expIdx, lenIdx, bndIdx, mkNatIdx, rawPrevIdx,
    gValStr, gExp, gLen, gBnd, gMkNat, gRawPrev,
    hSubCall, hValStrCall, hValStrAd, hValStrRow, hExpCall, hExpAd, hExpRow,
    hLenCall, hLenAd, hLenRow, hBndCall, hBndAd, hBndRow,
    hMkNatCall, hMkNatAd, hMkNatRow, hRawPrevCall, hRawPrevAd, hRawPrevRow⟩

/-- OOM trap propagation through `ResidentString.rawPrevFunction` (mirror of `rawPrev_general_runs`). -/
private theorem rawPrev_oom_runs {sm : FwModule} {n : Wasm.Module}
    {idx valStrIdx lenIdx bndIdx mkNatIdx natSubIdx expIdx g : Nat}
    {gf gValStr gLen gBnd gExp : Wasm.Function}
    {t : MemoryState} {b : Wasm.Store Unit} {ws wp : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hBndCall : FirTalos.callIndex? sm (.declaration ResidentString.isBoundaryName) = some bndIdx)
    (hMkNatCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mkNatIdx)
    (hSubCall : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.sub)) = some natSubIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawPrevFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hBndA : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gBnd)
    (hBndF : n.funcs[bndIdx]? = some gBnd)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hRep : NaturalRep t wp p)
    (hPos : 0 < p)
    (hU32Pos : 0 < p → p < UInt32.size →
      ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n mkNatIdx b [.i32 (UInt32.ofNat (String.Pos.Raw.prev s ⟨p⟩).byteIdx)] {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable")
    (hHighPos : UInt32.size ≤ p →
      ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n natSubIdx b [.i32 3, .i32 (UInt32.ofNat wp.value)] {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 6 7 ++
      [.localGet 7, .iff 0 0 [.localGet 1, .const 3, .call natSubIdx, .ret] [],
       .localGet 6, .eqz, .iff 0 0 [.const 1, .ret] [],
       .localGet 0, .call lenIdx, .localSet 5,
       .localGet 6, .localGet 5, .gtU, .iff 0 0
         [.localGet 6, .const 1, .sub, .call mkNatIdx, .ret] [],
       .localGet 6, .const 1, .sub, .localSet 6,
       .loop 0 0 [
         .localGet 0, .localGet 5, .localGet 6, .call bndIdx, .iff 0 0
           [.localGet 6, .call mkNatIdx, .ret]
           [.localGet 6, .const 1, .sub, .localSet 6, .br 1]]] ++
      FirTalos.functionTerminal sm ResidentString.rawPrevFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.isBoundaryName, bndIdx),
      (ResidentString.makeNatural32Name, mkNatIdx),
      (ResidentBigNumeric.externalName `Nat.sub, natSubIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hBndCall, hMkNatCall, hSubCall])
      (by simp only [ResidentString.rawPrevFunction, bigNatExtName_sub]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawPrevFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  have hSizeS : s.toByteArray.data.toList.length = s.utf8ByteSize := by
    rw [Array.length_toList]; exact String.size_toByteArray
  refine traps_of_wp (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFound) ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hRep) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  refine wp_loadPositionParts pos hClosed hMem hRep (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro lowV highV hHighZ hHighNzImp
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 6 - 2 = 4 by decide, show 7 - 2 = 5 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 6 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hHighNz : highV ≠ 0
  · rw [ite_eq_left hHighNz]
    have hGeU32 : UInt32.size ≤ p := hHighNzImp hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact wp_call_trap (hHighPos hGeU32) rfl
  · push Not at hHighNz
    rw [ite_eq_right (by simp [hHighNz]), Wasm.wp_nil]; dsimp only
    obtain ⟨hPLtU32, hLowEq, _⟩ := hHighZ hHighNz
    have hPNe0 : p ≠ 0 := Nat.ne_of_gt hPos
    have hU32Ne0 : UInt32.ofNat p ≠ 0 := by
      intro hEq; apply hPNe0
      have := congrArg UInt32.toNat hEq
      rwa [UInt32.toNat_ofNat_of_lt' hPLtU32] at this
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, hLowEq, Wasm.wp_eqz_cons, hU32Ne0]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
      List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_gtU_cons]
    have hSub1 : UInt32.ofNat p - 1 = UInt32.ofNat (p - 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' hPLtU32,
        UInt32.toNat_ofNat_of_lt' (by omega : p - 1 < UInt32.size)]
      change (UInt32.size - 1 + p) % UInt32.size = p - 1
      rw [hU32] at hPLtU32 ⊢; omega
    by_cases hGtLen : s.utf8ByteSize < p
    · have hU32Gt : UInt32.ofNat s.utf8ByteSize < UInt32.ofNat p := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hPLtU32]
        exact hGtLen
      simp only [hU32Gt, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_sub_cons, List.length_cons, List.length_nil,
        show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, hSub1]
      have hPrevEq : p - 1 = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
        rw [← wasmRawPrev_eq_prev s ⟨p⟩]; unfold wasmRawPrev; dsimp only
        rw [stringUtf8Bytes_eq_toByteArray, hSizeS, ite_eq_right (by simp [hPNe0]), ite_eq_left hGtLen]
      rw [hPrevEq]
      exact wp_call_trap (hU32Pos hPos hPLtU32) rfl
    · have hPLeLen : p ≤ s.utf8ByteSize := by omega
      have hNotU32Gt : ¬ (UInt32.ofNat s.utf8ByteSize < UInt32.ofNat p) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hPLtU32]
        exact hGtLen
      simp only [hNotU32Gt, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]; dsimp only
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.length_cons, List.length_nil,
        show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
        List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
        hSub1, hHighNz]
      let Inv : Wasm.AssertionF Unit := fun st loc =>
        st = b ∧ ∃ k : Nat, k < s.utf8ByteSize ∧
          wasmPrevScan s.toByteArray.data.toList k = (String.Pos.Raw.prev s ⟨p⟩).byteIdx ∧
          loc = { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
                  locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat s.utf8ByteSize),
                    .i32 (UInt32.ofNat k), .i32 0], values := [] }
      let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ loc =>
        match loc.get 6 with
        | some (.i32 v) => v.toNat
        | _ => 0
      have hPrevInit : wasmPrevScan s.toByteArray.data.toList (p - 1) = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
        rw [← wasmRawPrev_eq_prev s ⟨p⟩]; unfold wasmRawPrev; dsimp only
        rw [stringUtf8Bytes_eq_toByteArray, hSizeS, ite_eq_right (by simp [hPNe0]), ite_eq_right hGtLen]
      refine Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
        ⟨rfl, p - 1, by omega, hPrevInit, rfl⟩ ?_
      rintro st loc ⟨rfl, k, hkLt, hScanEq, rfl⟩
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 2 by decide,
        show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt (by omega : k < UInt32.size)) ?_
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      cases hBnd : wasmIsBoundary s.toByteArray.data.toList k with
      | true =>
        simp only [↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil,
          show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
        have hKEqPrev : k = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
          rw [← hScanEq]
          cases k with
          | zero => rfl
          | succ k' => unfold wasmPrevScan; rw [ite_eq_left hBnd]
        rw [hKEqPrev]
        exact wp_call_trap (hU32Pos hPos hPLtU32) rfl
      | false =>
        have hKPos : 0 < k := by
          by_contra hK0; push Not at hK0
          have hEq0 : k = 0 := by omega
          subst hEq0
          have h0Valid : String.Pos.Raw.isValid s ⟨0⟩ = true :=
            decide_eq_true (String.Pos.Raw.isValid_zero (s := s))
          rw [← wasmIsBoundary_eq_isValid s ⟨0⟩, stringUtf8Bytes_eq_toByteArray] at h0Valid
          rw [h0Valid] at hBnd; cases hBnd
        have hKSub1 : UInt32.ofNat k - 1 = UInt32.ofNat (k - 1) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by omega : k - 1 < UInt32.size)]
          change (UInt32.size - 1 + k) % UInt32.size = k - 1
          rw [hU32] at hLenLt ⊢; omega
        have hScanStep : wasmPrevScan s.toByteArray.data.toList (k - 1) = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
          rw [← hScanEq]
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          conv_rhs => unfold wasmPrevScan
          rw [ite_eq_right (by simp [hBnd])]
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
          List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
          hKSub1]
        refine ⟨⟨rfl, k - 1, by omega, hScanStep, rfl⟩, ?_⟩
        simp only [μ, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
          List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k - 1 < UInt32.size)]
        omega

/-- `Operates` for `String.Pos.Raw.prev` over `tableHostIn` and `Mode` (covering all canonical `Nat`
positions — `0`, `0 < p < 2^32`, 1-limb `[2^32, 2^64 - 1]`, and arbitrary multi-limb `≥ 2^64` —
across reuse, bump, and OOM)! -/
private theorem prevOperates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ PrevTyped m n)
      (posRawAllocMakeFor ``String.Pos.Raw.prev) (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have hNm : nm = ``String.Pos.Raw.prev := typed.1
  subst hNm
  have key : row.key = .external ``String.Pos.Raw.prev := by
    have eq' : targetOf art.source row = .declaration ``String.Pos.Raw.prev := eq
    unfold targetOf at eq'
    split at eq'
    · next k => cases eq'; exact k
    · cases eq'
  have teq : t = .declaration ``String.Pos.Raw.prev := eq
  rw [teq] at made
  obtain ⟨_, _, call, rfl⟩ := made
  have hSrcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨fnIdx, rfl, hIdx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base hSrcAt key hit call
  obtain ⟨kRaw, actualFn, hAtIdx, hMemK, hEqK, hAdaptK, hFnRow⟩ :=
    decoded_func_of_callIndex site.bytes hIdx
  have hKept : Kept art.linked.functions (posRawAllocGroup ``String.Pos.Raw.prev) := by
    intro u hu present
    obtain ⟨h', hMem', hMv⟩ := moved u hu present
    exact ⟨h', hMem', moved_same_of_still hMv (posRawAllocGroup_still (.inr (.inl rfl)) u hu)⟩
  have hRawPrevName : (posRawHelper ``String.Pos.Raw.prev).name = ResidentString.rawPrevFunction.name := by
    have h1 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.next := by decide
    simp [posRawHelper, h1, h2, h3]
  have hHeadPresent : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawPrevFunction.name :=
    ⟨kRaw, hMemK, hEqK.trans hRawPrevName⟩
  obtain ⟨natSub, pos, valStrIdx, expIdx, lenIdx, bndIdx, mkNatIdx, rawPrevIdx,
    gValStr, gExp, gLen, gBnd, gMkNat, gRawPrev,
    hNatSubCall, hValStrCall, hValStrAd, hValStrRow, hExpCall, hExpAd, hExpRow,
    hLenCall, hLenAd, hLenRow, hBndCall, hBndAd, hBndRow,
    hMkNatCall, hMkNatAd, hMkNatRow, hRawPrevCall, hRawPrevAd, hRawPrevRow⟩ :=
    decode_prev_suite site.compiled site.bytes site.frontier hKept hHeadPresent
  have hIdxEq : fnIdx = rawPrevIdx := by
    rw [hRawPrevName] at hIdx; exact Option.some.inj (hIdx.symm.trans hRawPrevCall)
  subst hIdxEq
  have hClosed := natSub.big.closed
  have hMem32 := natSub.big.memory32
  refine posRawAlloc_step_operates (stepFn := fun str posVal => (String.Pos.Raw.prev str ⟨posVal⟩).byteIdx)
    site orig at_ key (by decide) rfl rfl (fun str posVal c2 hRead => by
      have hReadS : Leaf.read (α := String) (.leaf (.string str)) = some str := rfl
      simp [scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
        word64Table, usizeTable, stringTable, fn2, fn2?, hReadS, hRead, Leaf.give])
    typed.2 hRawPrevRow store mode ?_
  intro a b rel t ws wp str posVal hResMem hStrAt hRep hLiveP
  have hSizeS : str.toByteArray.data.toList.length = str.utf8ByteSize := by
    rw [Array.length_toList]; exact String.size_toByteArray
  by_cases hZero : posVal = 0
  · -- `posVal = 0`: `(prev str ⟨0⟩).byteIdx = 0`, immediate `1`, ZERO allocation!
    have hPrev0 : (String.Pos.Raw.prev str ⟨posVal⟩).byteIdx = 0 := by
      subst hZero; rw [← wasmRawPrev_eq_prev str ⟨0⟩]; simp [wasmRawPrev]
    have hFits0 : (String.Pos.Raw.prev str ⟨posVal⟩).byteIdx ≤ maxImmediatePayload := by
      rw [hPrev0]; exact Nat.zero_le _
    refine .inl ⟨hFits0, fun tail => ?_⟩
    have hEnc0 : UInt32.ofNat (Word32.encodeImmediate (String.Pos.Raw.prev str ⟨posVal⟩).byteIdx hFits0).value = 1 := by
      simp [Word32.encodeImmediate, hPrev0]
    rw [hEnc0]
    exact rawPrev_general_runs pos hClosed hValStrCall hLenCall hBndCall hMkNatCall hNatSubCall hExpCall
      hRawPrevAd hRawPrevRow hValStrAd hValStrRow hLenAd hLenRow hBndAd hBndRow hExpAd hExpRow
      hResMem hStrAt hRep
      (fun _ => ⟨rfl, rfl⟩)
      (fun hPos _ => (Nat.ne_of_gt hPos hZero).elim)
      (fun hGe => (by have : UInt32.size = 4294967296 := rfl; omega : False).elim)
  · have hPos : 0 < posVal := Nat.pos_of_ne_zero hZero
    by_cases hLt32 : posVal < UInt32.size
    · -- `0 < posVal < UInt32.size`: `(prev str ⟨posVal⟩).byteIdx < posVal < UInt32.size`, via `makeNatural32`!
      set prv := (String.Pos.Raw.prev str ⟨posVal⟩).byteIdx
      have hPrvLt32 : prv < UInt32.size := by
        have hScanLe : ∀ bs k, wasmPrevScan bs k ≤ k := by
          intro bs k; induction k with
          | zero => simp [wasmPrevScan]
          | succ k ih => unfold wasmPrevScan; split <;> omega
        have hPrvLe : prv ≤ posVal := by
          dsimp only [prv]; rw [← wasmRawPrev_eq_prev str ⟨posVal⟩]
          unfold wasmRawPrev; dsimp only
          simp only [beq_iff_eq, hZero, ↓reduceIte]
          split
          · omega
          · exact Nat.le_trans (hScanLe _ (posVal - 1)) (Nat.sub_le posVal 1)
        omega
      have hLimbs1 : (naturalLimbs prv).length = 1 := by
        rw [naturalLimbs]
        have hLt64 : prv < UInt64.size := Nat.lt_trans hPrvLt32 (by decide)
        simp [hLt64]
      have hAlign40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs prv).length) = 40 := by
        rw [hLimbs1]; rfl
      have hMkAt := natSub.big.core.makeNaturalAt
      rw [hClosed] at hMkAt
      rcases makeNatural32_helperStore_outcome store hClosed hMem32
          natSub.big.allocCall natSub.big.allocAdapted natSub.big.allocFound
          natSub.big.oneLimbCall natSub.big.oneLimbAdapted natSub.big.oneLimbFound
          natSub.big.core.makeNaturalFound natSub.big.core.makeNaturalAdapted
          (by simpa using hMkAt)
          hMkNatAd hMkNatRow rel prv hPrvLt32 with
        ⟨hFits, hMkRun⟩ | ⟨hLarge, hRest⟩
      · refine .inl ⟨hFits, fun tail => ?_⟩
        exact rawPrev_general_runs pos hClosed hValStrCall hLenCall hBndCall hMkNatCall hNatSubCall hExpCall
          hRawPrevAd hRawPrevRow hValStrAd hValStrRow hLenAd hLenRow hBndAd hBndRow hExpAd hExpRow
          hResMem hStrAt hRep
          (fun hZ => (hZero hZ).elim)
          (fun _ _ => tw_mono (hMkRun []) (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl, rfl⟩))
          (fun hGe => (Nat.not_lt_of_ge hGe hLt32).elim)
      · refine .inr ⟨hLarge, by rw [hLimbs1]; decide, by rw [hAlign40]; decide, ?_⟩
        rcases hRest with ⟨s', rest, addr, b', hAllocIn, hRel', hMkRun⟩ | ⟨hTake, hOomCond, hMkOom⟩
        · refine .inl ⟨s', rest, addr, b', hAllocIn, hRel', fun tail => ?_⟩
          exact rawPrev_general_runs pos hClosed hValStrCall hLenCall hBndCall hMkNatCall hNatSubCall hExpCall
            hRawPrevAd hRawPrevRow hValStrAd hValStrRow hLenAd hLenRow hBndAd hBndRow hExpAd hExpRow
            hResMem hStrAt hRep
            (fun hZ => (hZero hZ).elim)
            (fun _ _ => tw_mono (hMkRun []) (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl, rfl⟩))
            (fun hGe => (Nat.not_lt_of_ge hGe hLt32).elim)
        · rw [hAlign40]
          refine .inr ⟨hTake, hOomCond, fun tail => ?_⟩
          exact rawPrev_oom_runs pos hClosed hValStrCall hLenCall hBndCall hMkNatCall hNatSubCall hExpCall
            hRawPrevAd hRawPrevRow hValStrAd hValStrRow hLenAd hLenRow hBndAd hBndRow hExpAd hExpRow
            hResMem hStrAt hRep hPos (fun _ _ => hMkOom []) (fun hGe => (Nat.not_lt_of_ge hGe hLt32).elim)
    · -- `UInt32.size ≤ posVal`: `(prev str ⟨posVal⟩).byteIdx = posVal - 1`, via `natSub_allocating_refines`!
      have hGe32 : UInt32.size ≤ posVal := Nat.le_of_not_lt hLt32
      have hLenLt : str.utf8ByteSize < UInt32.size := by
        obtain ⟨hdrS, hSH⟩ := hStrAt
        have := hSH.lenFits; have hU32 : UInt32.size = 4294967296 := rfl
        have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
      have hPrevEq : (String.Pos.Raw.prev str ⟨posVal⟩).byteIdx = posVal - 1 := by
        rw [← wasmRawPrev_eq_prev str ⟨posVal⟩]; unfold wasmRawPrev; dsimp only
        rw [stringUtf8Bytes_eq_toByteArray, hSizeS]
        simp only [beq_iff_eq, hZero, ↓reduceIte, show str.utf8ByteSize < posVal by omega]
      rw [hPrevEq]
      have h1Fits : (1 : Nat) ≤ maxImmediatePayload := by decide
      have hRep1 : NaturalRep t (Word32.encodeImmediate 1 h1Fits) 1 := .immediate h1Fits rfl
      have hLive1 : LiveNaturalBlock a.host.runtime.heap (Word32.encodeImmediate 1 h1Fits) 1 := .inl ⟨h1Fits, rfl⟩
      have hOut := natSub_allocating_refines store.allocating natSub (tail := []) rel hResMem hRep hRep1
        hLiveP hLive1
      have hCapPred : (naturalLimbs (posVal - 1)).length < 536870908 := by
        have h1 := naturalRep_limbCount_le_bound hResMem hRep
        have h2 := naturalLimbs_pred_length_le posVal
        omega
      have hW1Val : UInt32.ofNat (Word32.encodeImmediate 1 h1Fits).value = (3 : UInt32) := rfl
      rw [hW1Val] at hOut
      refine natOpOutcome_to_posRawArm (V := V) (view := view) (full := full) hCapPred ?_
      cases hOut with
      | immediate hFits hRun =>
        refine .immediate hFits fun tail => ?_
        exact rawPrev_general_runs pos hClosed hValStrCall hLenCall hBndCall hMkNatCall hNatSubCall hExpCall
          hRawPrevAd hRawPrevRow hValStrAd hValStrRow hLenAd hLenRow hBndAd hBndRow hExpAd hExpRow
          hResMem hStrAt hRep (fun hZ => (hZero hZ).elim) (fun _ hLt => (Nat.not_lt_of_ge hGe32 hLt).elim)
          (fun _ => tw_mono hRun (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl, rfl⟩))
      | allocated hLarge s' rest addr b' hAllocIn hRel' hRun =>
        refine .allocated hLarge s' rest addr b' hAllocIn hRel' fun tail => ?_
        exact rawPrev_general_runs pos hClosed hValStrCall hLenCall hBndCall hMkNatCall hNatSubCall hExpCall
          hRawPrevAd hRawPrevRow hValStrAd hValStrRow hLenAd hLenRow hBndAd hBndRow hExpAd hExpRow
          hResMem hStrAt hRep (fun hZ => (hZero hZ).elim) (fun _ hLt => (Nat.not_lt_of_ge hGe32 hLt).elim)
          (fun _ => tw_mono hRun (by rintro st' vs ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl, rfl⟩))
      | oom hLarge hNoRoom hFull hView hTrap =>
        refine .oom hLarge hNoRoom hFull hView fun tail => ?_
        exact rawPrev_oom_runs pos hClosed hValStrCall hLenCall hBndCall hMkNatCall hNatSubCall hExpCall
          hRawPrevAd hRawPrevRow hValStrAd hValStrRow hLenAd hLenRow hBndAd hBndRow hExpAd hExpRow
          hResMem hStrAt hRep hPos (fun _ hLt => (Nat.not_lt_of_ge hGe32 hLt).elim) (fun _ => hTrap)

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn` for `String.Pos.Raw.prev`**
across ALL canonical `Nat` positions (`0`, `0 < p < 2^32`, 1-limb `[2^32, 2^64 - 1]`, and arbitrary
multi-limb `≥ 2^64`), covering free-list reuse, bump allocation, and marked OOM in both observing
and bounded runs! -/
noncomputable def prevEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ PrevTyped m n
  owns t := t = .declaration ``String.Pos.Raw.prev
  owned := by rintro m t ⟨n, rfl, h⟩; rw [h.1]
  make := posRawAllocMakeFor ``String.Pos.Raw.prev
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro m n ⟨_, eq, h⟩; cases eq; exact allocNames h.toAllocTyped
  ordinary := by rintro m n d attr ⟨_, eq, h⟩ found ext; cases eq; exact allocOrdinary h.toAllocTyped found ext
  free := by
    rintro _ _ _ _ ⟨rfl, _, _, rfl⟩ g mem
    exact posRawAllocGroup_free (.inr (.inl rfl)) g mem
  falls := by
    rintro _ _ _ _ ⟨_, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact served_prev.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact served_prev.related p t }
  installed := prevInstalled
  operates := prevOperates

end PrevEntry

/-! ## Section 6: Combined joint-table entries (`entry` & `withStringPosRawRead`) -/

/-- **Combined unconditional `HelperEntry tablePrimitives tableHostIn`** uniting
`String.Pos.Raw.next` (`nextEntry`) and `String.Pos.Raw.prev` (`prevEntry`). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  nextEntry.union prevEntry (by
    intro t h1 h2
    rw [h1] at h2
    have hNe : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.prev := by decide
    exact hNe (CallTarget.declaration.inj h2))

/-- **Combined `String.Pos.Raw` joint-table entry** uniting `JointStringPosRaw.entry.released`
(`String.Pos.Raw.{get, isValid}`) with `entry` (`String.Pos.Raw.{next, prev}`) — covering 4/5
`String.Pos.Raw.*` primitives in a single `HelperEntry tablePrimitives tableHostIn`! -/
noncomputable def withStringPosRawRead : HelperEntry tablePrimitives tableHostIn :=
  readReleased.union entry (by
    rintro t ⟨n, rfl, h1 | h1⟩ (h2 | h2)
    · exact absurd (CallTarget.declaration.inj h2) (by rw [h1]; decide)
    · exact absurd (CallTarget.declaration.inj h2) (by rw [h1]; decide)
    · exact absurd (CallTarget.declaration.inj h2) (by rw [h1]; decide)
    · exact absurd (CallTarget.declaration.inj h2) (by rw [h1]; decide))

end FirTalos.Linking.Joint.StringPosRawAlloc
