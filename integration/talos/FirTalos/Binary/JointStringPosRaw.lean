import Batteries.Tactic.OpenPrivate
import Fir.Compiler.NumberAdmission
import FirTalos.Binary.BinaryNamesValid
import FirTalos.Binary.ExternalWordImports
import FirTalos.Binary.FixedWidthNatContract
import FirTalos.Binary.JointHelpers
import FirTalos.Binary.JointNumberSteps
import FirTalos.Binary.StringPosRawContract

/-!
# `String.Pos.Raw` as a joint table entry (reads) + linker installation (allocating ops)

Provides two clean pieces built directly on `JointTable.lean`, `LinkerStringPosRaw.lean`,
and `StringPosRawContract.lean`:

1. **Complete unconditional `HelperEntry tablePrimitives tableHost` (`entry`)** for the
   two non-allocating `String.Pos.Raw` read primitives (`String.Pos.Raw.get` and
   `String.Pos.Raw.isValid`):
   - `covers` checks only the source declaration signature (`ReadTyped`) with **zero**
     argument conditions;
   - `canonicalNaturalHeap_of_memRel` derives `CanonicalNaturalHeap` (`NaturalValidatorAdmission`)
     unconditionally from `MemRel true` + `Mirrors` via `Numbers.natural_admission`;
   - `readInstalled` installs each helper in `.stringOperationsAvailable` (with or without
     `String.ofList` imported) and ships its exact minimal closed helper group
     (`rawGetGroup` of 15 helpers for `get`; `rawIsValidGroup` of 12 helpers for `isValid`,
     so neither op requires the other to be imported).
2. **Linker installation & metadata (`allocInstalled`, `allocNames`, `allocOrdinary`,
   `allocFree`, `allocFalls`, `allocScratch`, `allocReserved`)** for the three allocating
   `String.Pos.Raw` primitives (`String.Pos.Raw.next`, `String.Pos.Raw.prev`,
   `String.Pos.Raw.extract`), ready to snap into `HelperEntry` once allocating `Served` lands.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.StringPosRaw

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.StringPosRawContract
open FirTalos.Binary.LinkerNatArith (NaturalRep CanonicalNaturalHeap CanonicalNatLiveCall
  canonicalNatLiveTarget canonicalNatLive_observe_none naturalRep_of_specValueRel)
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linking.Joint
open Fir.Wasm.Emit.BinaryNames (prepare)
open private applyStep applySteps isTailCallStep callSiteRewritesForStep helperTailCalls
  applyPersistentPlan sourceTailCalls
  from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private HasExtImport hasExtImport_of_runtime_filter hasExtImport_of_decl_filter
  from FirTalos.Binary.NatDecisionContract
open FirTalos.Linking.FixedWidthNat (HasNames)
open FirTalos.Linker (persistentPlan probeModule)
open private rewriteFunctionBatch_name plan_hasNames_of_old hasNames_of_has hasNames_of_names
  has_of_stay tailCall_rewriteFunction_name from FirTalos.Binary.FixedWidthNatContract

/-! ## Section 1: Source declarations, host side (`Served`), and unconditional canonicality -/

/-- The two non-allocating `String.Pos.Raw` read primitives. -/
def IsPosRawReadDecl (n : Name) : Prop :=
  n = ``String.Pos.Raw.get ∨ n = ``String.Pos.Raw.isValid

/-- The three allocating `String.Pos.Raw` primitives. -/
def IsPosRawAllocDecl (n : Name) : Prop :=
  n = ``String.Pos.Raw.next ∨ n = ``String.Pos.Raw.prev ∨ n = ``String.Pos.Raw.extract

/-- All five `String.Pos.Raw.*` primitives in `stringTable`. -/
def IsPosRawDecl (n : Name) : Prop :=
  IsPosRawReadDecl n ∨ IsPosRawAllocDecl n

theorem IsPosRawReadDecl.not_read {n : Name} (h : IsPosRawReadDecl n) : isArrayRead n = false := by
  rcases h with rfl | rfl <;> decide

theorem IsPosRawReadDecl.not_flat {n : Name} (h : IsPosRawReadDecl n) :
    ¬ Binary.ExternalNames.Flat n := by
  rintro ⟨s, eq⟩
  rcases h with rfl | rfl <;> cases eq

theorem IsPosRawAllocDecl.not_flat {n : Name} (h : IsPosRawAllocDecl n) :
    ¬ Binary.ExternalNames.Flat n := by
  rintro ⟨s, eq⟩
  rcases h with rfl | rfl | rfl <;> cases eq

theorem IsPosRawDecl.not_flat {n : Name} (h : IsPosRawDecl n) :
    ¬ Binary.ExternalNames.Flat n :=
  h.elim IsPosRawReadDecl.not_flat IsPosRawAllocDecl.not_flat

/-- Source declaration signature for `String.Pos.Raw.get` and `String.Pos.Raw.isValid`. -/
def ReadTyped (m : Spec.Module) (n : Name) : Prop :=
  IsPosRawReadDecl n ∧
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧
    ImpureType.ofExpr? d.type =
      some (if n = ``String.Pos.Raw.get then .scalar .uint32 else .scalar .uint8)

/-- Source declaration signature for `String.Pos.Raw.{next, prev, extract}`. -/
def AllocTyped (m : Spec.Module) (n : Name) : Prop :=
  IsPosRawAllocDecl n ∧
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    (if n = ``String.Pos.Raw.extract then
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject, some .tobject] ∧
      ImpureType.ofExpr? d.type = some .object
     else
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .object, some .tobject] ∧
      ImpureType.ofExpr? d.type = some .tobject)

theorem host_same {m : Spec.Module} {n : Name} (h : IsPosRawReadDecl n)
    (io : (m.metaOf n).publicIO = false)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    tableHost m n args s w = scalarExternalTarget m n args s w := by
  simp [tableHost, h.not_read, scalarExternalTarget, withPublicHost, io]

theorem request_private {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry)
    {q : Spec.Request .bits32} (wf : q.wellFormed m) :
    (m.metaOf q.name).publicIO = false ∧ q.publicIO = false := by
  obtain ⟨_, d, found, ext, _, _, io, _⟩ := wf
  have := p.priv _ d found _ ext
  exact ⟨this, io.symm.trans this⟩

private theorem array_to_two {α : Type} {a : Array α} (h : a.size = 2) :
    ∃ x y, a = #[x, y] := by
  rcases a with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x l1 =>
    cases l1 with
    | nil => simp at h
    | cons y l2 =>
      cases l2 with
      | nil => exact ⟨x, y, rfl⟩
      | cons _ _ => simp at h

private theorem allLent_of_borrow {ps : Array Spec.Param} {xs : Array (Spec.Value .bits32)}
    (hB : ps.toList.all (·.borrow) = true) : allLent ps xs = true := by
  unfold allLent
  apply List.all_eq_true.mpr
  intro pair hMem
  have hP := (List.of_mem_zip hMem).1
  simp [List.all_eq_true.mp hB pair.1 hP]

private theorem content_of_admits_string {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdmit : Spec.ArgType.string.admits h v = true)
    (hLive : ∀ l, Spec.pointsTo v l → Spec.LiveAt h l) :
    ∃ s : String, content h v = some (.leaf (.string s)) := by
  cases v with
  | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdmit
  | object ref =>
    cases ref with
    | tagged _ _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdmit
    | heap l =>
      unfold Spec.ArgType.admits Spec.ArgType.admits.kind at hAdmit
      cases hAt : h[l]? with
      | none => simp [hAt] at hAdmit
      | some c =>
        rw [hAt] at hAdmit
        cases hObj : c.object with
        | string s =>
          obtain ⟨c', hAt', hLv⟩ := hLive l rfl
          cases Option.some.inj (hAt.symm.trans hAt')
          exact ⟨s, by simp [content, hAt, hLv, hObj, isLeaf]⟩
        | _ => simp [hObj] at hAdmit

private theorem content_of_admits_nat {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdmit : Spec.ArgType.nat.admits h v = true)
    (hLive : ∀ l, Spec.pointsTo v l → Spec.LiveAt h l) :
    ∃ (c : Content) (n : Nat), content h v = some c ∧ Leaf.read (α := Nat) c = some n := by
  cases v with
  | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdmit
  | object ref =>
    cases ref with
    | tagged n hb => exact ⟨.tagged n hb, n, rfl, rfl⟩
    | heap l =>
      unfold Spec.ArgType.admits Spec.ArgType.admits.kind at hAdmit
      cases hAt : h[l]? with
      | none => simp [hAt] at hAdmit
      | some c =>
        rw [hAt] at hAdmit
        cases hObj : c.object with
        | natural n =>
          obtain ⟨c', hAt', hLv⟩ := hLive l rfl
          cases Option.some.inj (hAt.symm.trans hAt')
          exact ⟨.leaf (.natural n), n, by simp [content, hAt, hLv, hObj, isLeaf], rfl⟩
        | _ => simp [hObj] at hAdmit

/-- The answer of `tablePrimitives` and `scalarPrimitives` at any typed live request for
`String.Pos.Raw.get` or `String.Pos.Raw.isValid`. -/
theorem answers {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : ReadTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (w : Nat) :
    ∃ x : Spec.ScalarValue .bits32,
      tablePrimitives.meaning q h w = .ok (.scalar x) h w none ∧
      scalarPrimitives.meaning q h w = .ok (.scalar x) h w none := by
  have hPub : q.publicIO = false := (request_private p wf).2
  obtain ⟨_, d, found, ext, params, result, _, mode, _, bound⟩ := wf
  obtain ⟨hNotPanic, hParamTypes, hBorrow, hResType⟩ := t.2 d found _ ext
  have hSz : q.args.size = 2 := by
    have hLen := congrArg List.length hParamTypes
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using hLen
  obtain ⟨a0, a1, hArgs⟩ := array_to_two hSz
  have hArgTypes : Spec.argTypes .bits32 q.name = some [.string, .nat] := by
    rcases t.1 with hEq | hEq <;> rw [hEq] <;> rfl
  simp only [Spec.Request.typed, hPub, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, Bool.and_true] at typed
  have hAd0 : Spec.ArgType.string.admits h a0 = true := by simpa using typed.1.2.1
  have hAd1 : Spec.ArgType.nat.admits h a1 = true := by simpa using typed.1.2.2
  have hLive0 : ∀ l, Spec.pointsTo a0 l → Spec.LiveAt h l :=
    fun l hp => live l (.root (by simp [hArgs]) hp)
  have hLive1 : ∀ l, Spec.pointsTo a1 l → Spec.LiveAt h l :=
    fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨s, hC0⟩ := content_of_admits_string hAd0 hLive0
  obtain ⟨c2, n, hC1, hReadN⟩ := content_of_admits_nat hAd1 hLive1
  have hContents : contents h q.args = some [.leaf (.string s), c2] := by
    simp [contents, hArgs, hC0, hC1]
  have hAllLent : allLent q.params q.args = true := by
    rw [params]; exact allLent_of_borrow hBorrow
  have hOwned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start p.accepted).1).mode found]
    rcases t.1 with hEq | hEq <;> rw [hEq] <;> rfl
  have hReadP : Leaf.read (α := String.Pos.Raw) c2 = some ⟨n⟩ := by
    change (Leaf.read (α := Nat) c2).map String.Pos.Raw.mk = some ⟨n⟩
    rw [hReadN]; rfl
  rcases t.1 with hGet | hValid
  · have hRes : q.result = .scalar .uint32 := by
      have := Option.some.inj (result.symm.trans hResType)
      simpa [hGet] using this
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s), c2]) =
        some (.scalar (.uint32 (String.Pos.Raw.get s ⟨n⟩).val)) := by
      rw [hGet]
      simp [leafTable, natTable, intTable, byteTable, word32Table, word64Table, usizeTable,
        stringTable, fn2, fn2?, hReadP, Leaf.give]
      rfl
    have hScalar : scalarPrimitives.meaning q h w =
        .ok (.scalar (.uint32 (String.Pos.Raw.get s ⟨n⟩).val)) h w none := by
      change leafMeaning (fun args => (leafTable q.name).bind (fun f => f args)) q h w = _
      unfold leafMeaning
      rw [hAllLent, hOwned, hContents]
      simp only [Option.bind_some, hTab, answerable, build, hRes,
        Spec.Value.matchesType, Spec.ScalarValue.type, Bool.true_and]
      rfl
    refine ⟨.uint32 (String.Pos.Raw.get s ⟨n⟩).val, ?_, hScalar⟩
    simp only [tablePrimitives, Contract.Primitives.select, hGet,
      show isArrayRead ``String.Pos.Raw.get = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact hScalar
  · have hRes : q.result = .scalar .uint8 := by
      have := Option.some.inj (result.symm.trans hResType)
      have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
      simpa [hValid, hNe] using this
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s), c2]) =
        some (.scalar (.uint8 (if String.Pos.Raw.isValid s ⟨n⟩ then 1 else 0))) := by
      rw [hValid]
      simp [leafTable, natTable, intTable, byteTable, word32Table, word64Table, usizeTable,
        stringTable, fn2, fn2?, hReadP, Leaf.give]
      rfl
    have hScalar : scalarPrimitives.meaning q h w =
        .ok (.scalar (.uint8 (if String.Pos.Raw.isValid s ⟨n⟩ then 1 else 0))) h w none := by
      change leafMeaning (fun args => (leafTable q.name).bind (fun f => f args)) q h w = _
      unfold leafMeaning
      rw [hAllLent, hOwned, hContents]
      simp only [Option.bind_some, hTab, answerable, build, hRes,
        Spec.Value.matchesType, Spec.ScalarValue.type, Bool.true_and]
      rfl
    refine ⟨.uint8 (if String.Pos.Raw.isValid s ⟨n⟩ then 1 else 0), ?_, hScalar⟩
    simp only [tablePrimitives, Contract.Primitives.select, hValid,
      show isArrayRead ``String.Pos.Raw.isValid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact hScalar

theorem served : Served tablePrimitives tableHost ReadTyped where
  total w p t wf typed live _ := let ⟨_, eq, _⟩ := answers p t wf typed live w; ⟨_, _, eq⟩
  related {m entry tables q h h' s am args w v} p t wf typed live mem vals ok := by
    obtain ⟨x, eq, reply⟩ := answers p t wf typed live w
    rw [eq] at ok
    cases ok
    refine .inr ⟨lane x, s, am, ?_, Nat.le_refl _, .refl _, mem, lane_rel x,
      Nat.le_refl _, Nat.le_add_right _ _⟩
    rw [host_same t.1 (request_private p wf).1]
    exact scalar_target p.priv wf live mem.heap vals reply

/-- **Unconditional `CanonicalNaturalHeap` from `MemRel true` and `Mirrors`.**
Every live heap-backed `.natural n` cell in `h` satisfies `NaturalValidatorAdmission`
via `Numbers.natural_admission`, so `entry` requires zero argument premises. -/
theorem canonicalNaturalHeap_of_memRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat}
    (view : Mirrors start s t) (base : heapBase ≤ start)
    (rel : MemRel true tables h s am) :
    CanonicalNaturalHeap h s am := by
  intro l c a hdr cell alive map read n is
  obtain ⟨hdr', adm⟩ := natural_admission rel.heap rel.2 cell alive map is
    (Nat.le_trans base (view.above read))
  have eq := Except.ok.inj (adm.headerRead.symm.trans read)
  subst eq
  exact adm

/-- Every `TypedCall` on a mirrored heap with `heapBase ≤ start` is unconditionally
a `CanonicalNatLiveCall`. -/
theorem canonicalNatLive_of_typedCall {m : Spec.Module} {tables : ClosureTables}
    {start : Nat} {s t : MemoryState} {n : Name} {args : Array ConcreteValue}
    (view : Mirrors start s t) (base : heapBase ≤ start)
    (call : TypedCall m tables n args s) :
    CanonicalNatLiveCall m tables n args s := by
  obtain ⟨q, h, am, eq, wf, _, live, mem, vals⟩ := call
  exact ⟨q, h, am, eq, wf, live, mem, canonicalNaturalHeap_of_memRel view base mem, vals⟩

/-! ## Section 2: Minimal closed helper groups for `String.Pos.Raw` -/

/-- The 3 `ResidentNumeric` helpers used by `String.Pos.Raw` reads. -/
def numReadHelpers : List FwFunction := [
  ResidentNumeric.validateNaturalFunction,
  ResidentNumeric.naturalLowFunction,
  ResidentNumeric.naturalHighFunction]

/-- The 5 `ResidentBigNumeric` helpers used by `String.Pos.Raw` reads. -/
def bigPosReadHelpers : List FwFunction := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction]

/-- The 7 `ResidentBigNumeric` helpers referenced directly across all 5 `String.Pos.Raw.*` helpers
(adds `natAdd` and `natSub` for `next`/`prev`). -/
def bigPosAllHelpers : List FwFunction :=
  bigPosReadHelpers ++ [ResidentBigNumeric.natAddFunction, ResidentBigNumeric.natSubFunction]

/-- The 7 `ResidentString` functions behind `String.Pos.Raw.get`. -/
def rawGetStringDeps : List FwFunction := [
  ResidentString.rawGetFunction,
  ResidentString.decodeCharFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.utf8WidthFunction,
  ResidentString.isBoundaryFunction]

/-- The 5 `ResidentString` functions behind `String.Pos.Raw.isValid`. -/
def rawIsValidStringDeps : List FwFunction := [
  ResidentString.rawIsValidFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction,
  ResidentString.isBoundaryFunction]

/-- Minimal 15-function closed helper group for `String.Pos.Raw.get` (head = `rawGetFunction`).
Does NOT include `rawIsValidFunction`. -/
def rawGetGroup : List FwFunction :=
  rawGetStringDeps ++ bigPosReadHelpers ++ numReadHelpers

/-- Minimal 12-function closed helper group for `String.Pos.Raw.isValid` (head = `rawIsValidFunction`).
Does NOT include `rawGetFunction`, `decodeCharFunction`, `utf8WidthFunction`, or
`ResidentNumeric.validateNaturalFunction`. -/
def rawIsValidGroup : List FwFunction :=
  rawIsValidStringDeps ++ bigPosReadHelpers ++
    [ResidentNumeric.naturalLowFunction, ResidentNumeric.naturalHighFunction]

private theorem rawGetGroup_sub : ∀ f ∈ rawGetGroup, f ∈ stringPosRawReadGroup := by
  intro f hf
  simp only [rawGetGroup, rawGetStringDeps, bigPosReadHelpers, numReadHelpers,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stringPosRawReadGroup]

private theorem rawIsValidGroup_sub : ∀ f ∈ rawIsValidGroup, f ∈ stringPosRawReadGroup := by
  intro f hf
  simp only [rawIsValidGroup, rawIsValidStringDeps, bigPosReadHelpers,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stringPosRawReadGroup]

private theorem numReadHelpers_sub : ∀ f ∈ numReadHelpers, f ∈ stringPosRawReadGroup := by
  intro f hf
  simp only [numReadHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> simp [stringPosRawReadGroup]

private theorem bigPosReadHelpers_sub : ∀ f ∈ bigPosReadHelpers, f ∈ stringPosRawReadGroup := by
  intro f hf
  simp only [bigPosReadHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [stringPosRawReadGroup]

theorem rawGetGroup_free : ∀ f ∈ rawGetGroup, Linker.Free f.name :=
  fun f hf => stringPosRawReadGroup_free f (rawGetGroup_sub f hf)

theorem rawGetGroup_still : ∀ f ∈ rawGetGroup, Still f.body :=
  fun f hf => stringPosRawReadGroup_still f (rawGetGroup_sub f hf)

theorem rawGetGroup_isHelper : ∀ f ∈ rawGetGroup, isHelper f.name = true :=
  fun f hf => stringPosRawReadGroup_isHelper f (rawGetGroup_sub f hf)

theorem rawGetGroup_nonempty : ∀ f ∈ rawGetGroup, f.body ≠ [] :=
  fun f hf => stringPosRawReadGroup_nonempty f (rawGetGroup_sub f hf)

theorem rawIsValidGroup_free : ∀ f ∈ rawIsValidGroup, Linker.Free f.name :=
  fun f hf => stringPosRawReadGroup_free f (rawIsValidGroup_sub f hf)

theorem rawIsValidGroup_still : ∀ f ∈ rawIsValidGroup, Still f.body :=
  fun f hf => stringPosRawReadGroup_still f (rawIsValidGroup_sub f hf)

theorem rawIsValidGroup_isHelper : ∀ f ∈ rawIsValidGroup, isHelper f.name = true :=
  fun f hf => stringPosRawReadGroup_isHelper f (rawIsValidGroup_sub f hf)

theorem rawIsValidGroup_nonempty : ∀ f ∈ rawIsValidGroup, f.body ≠ [] :=
  fun f hf => stringPosRawReadGroup_nonempty f (rawIsValidGroup_sub f hf)

open private calls_of_declCalls declCalls hasRuntimeCall from FirTalos.Binary.LinkerNatArith
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall

private theorem group_of_subset_names {gs : List FwFunction} {ns : List Name}
    (hSub : ∀ f ∈ gs, f ∈ stringPosRawReadGroup)
    (hNames : gs.map (·.name) = ns)
    (hCalls : ∀ f ∈ gs, hasRuntimeCall f.body = false ∧
      ∀ n ∈ declCalls f.body, n ∈ ns) :
    Group gs := by
  intro f hf
  refine ⟨(stringPosRawReadGroup_group f (hSub f hf)).1, ?_⟩
  obtain ⟨hNoRt, hIn⟩ := hCalls f hf
  refine calls_of_declCalls f.body hNoRt fun n hn => ?_
  have hMem : n ∈ gs.map (·.name) := hNames ▸ hIn n hn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hMem
  exact ⟨g, hg, rfl⟩

theorem numReadHelpers_group : Group numReadHelpers := by
  refine group_of_subset_names numReadHelpers_sub (ns := [
      `fir_numeric_validate_natural, `fir_numeric_natural_low, `fir_numeric_natural_high])
    (by decide +kernel) ?_
  intro f hf
  simp only [numReadHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem bigPosReadHelpers_group : Group bigPosReadHelpers := by
  refine group_of_subset_names bigPosReadHelpers_sub (ns := [
      `fir_big_numeric_validate_common, `fir_big_numeric_validate_natural,
      `fir_big_numeric_natural_count, `fir_big_numeric_natural_low, `fir_big_numeric_natural_high])
    (by decide +kernel) ?_
  intro f hf
  simp only [bigPosReadHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem rawGetGroup_group : Group rawGetGroup := by
  have hNames : rawGetGroup.map (·.name) = [
      `fir_ext_String_Pos_Raw_get, `fir_ext_String_decodeChar,
      `fir_string_expected_allocation, `fir_string_validate, `fir_string_byte_length,
      `fir_string_utf8_width, `fir_string_is_boundary,
      `fir_big_numeric_validate_common, `fir_big_numeric_validate_natural,
      `fir_big_numeric_natural_count, `fir_big_numeric_natural_low, `fir_big_numeric_natural_high,
      `fir_numeric_validate_natural, `fir_numeric_natural_low, `fir_numeric_natural_high] := by
    simp [rawGetGroup, rawGetStringDeps, bigPosReadHelpers, numReadHelpers,
      ResidentString.rawGetFunction, ResidentString.decodeCharFunction,
      ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
      ResidentString.byteLengthFunction, ResidentString.utf8WidthFunction,
      ResidentString.isBoundaryFunction,
      ResidentBigNumeric.validateCommonFunction, ResidentBigNumeric.validateNaturalFunction,
      ResidentBigNumeric.naturalCountFunction, ResidentBigNumeric.naturalLowFunction,
      ResidentBigNumeric.naturalHighFunction,
      ResidentNumeric.validateNaturalFunction, ResidentNumeric.naturalLowFunction,
      ResidentNumeric.naturalHighFunction,
      stringExtName_rawGet, stringExtName_decodeChar,
      ResidentString.expectedAllocationName, ResidentString.validateName,
      ResidentString.byteLengthName, ResidentString.utf8WidthName, ResidentString.isBoundaryName,
      ResidentBigNumeric.validateCommonName, ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName, ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName,
      ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName]
    exact ⟨rfl, rfl⟩
  refine group_of_subset_names rawGetGroup_sub hNames ?_
  intro f hf
  simp only [rawGetGroup, rawGetStringDeps, bigPosReadHelpers, numReadHelpers,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide +kernel, ?_⟩
    have hD : declCalls ResidentString.rawGetFunction.body = [
        ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
        ResidentString.isBoundaryName, `fir_ext_String_decodeChar] := by
      change [ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
        ResidentString.isBoundaryName, ResidentString.externalName `String.decodeChar] = _
      rw [stringExtName_decodeChar]
    rw [hD]; decide +kernel
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩

theorem rawIsValidGroup_group : Group rawIsValidGroup := by
  have hNames : rawIsValidGroup.map (·.name) = [
      `fir_ext_String_Pos_Raw_isValid,
      `fir_string_expected_allocation, `fir_string_validate, `fir_string_byte_length,
      `fir_string_is_boundary,
      `fir_big_numeric_validate_common, `fir_big_numeric_validate_natural,
      `fir_big_numeric_natural_count, `fir_big_numeric_natural_low, `fir_big_numeric_natural_high,
      `fir_numeric_natural_low, `fir_numeric_natural_high] := by
    simp [rawIsValidGroup, rawIsValidStringDeps, bigPosReadHelpers,
      ResidentString.rawIsValidFunction,
      ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
      ResidentString.byteLengthFunction, ResidentString.isBoundaryFunction,
      ResidentBigNumeric.validateCommonFunction, ResidentBigNumeric.validateNaturalFunction,
      ResidentBigNumeric.naturalCountFunction, ResidentBigNumeric.naturalLowFunction,
      ResidentBigNumeric.naturalHighFunction,
      ResidentNumeric.naturalLowFunction, ResidentNumeric.naturalHighFunction,
      stringExtName_rawIsValid,
      ResidentString.expectedAllocationName, ResidentString.validateName,
      ResidentString.byteLengthName, ResidentString.isBoundaryName,
      ResidentBigNumeric.validateCommonName, ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName, ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName]
    exact ⟨rfl, rfl⟩
  refine group_of_subset_names rawIsValidGroup_sub hNames ?_
  intro f hf
  simp only [rawIsValidGroup, rawIsValidStringDeps, bigPosReadHelpers,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## Section 3: Unconditional `ResidentString.internalizeAvailable` and `HelperInstalled` -/

section LinkerSide

open private implementationHelperNames rewriteInstruction rewriteFunction
  checkPrerequisites checkUnreserved sourceProviderCompatible functionSignature
  extractAliasFunction from Fir.Wasm.Emit.ResidentString
open private getTag_slots_id isShared_slots_id getObjTagNat_slots_id readProj_slots_id
  closureProj_slots_id closureMatch_slots_id allocator_slots_id constructors_slots_id
  literals_slots_id partialApps_slots_id setters_slots_id tagSetters_slots_id
  inc_slots_id releases_slots_id scalarBox_slots_id bigNumeric_slots_id natArith_slots_id
  fixedWidth_slots_id hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id arraysStrict_slots_id arraysTrustedStrict_slots_id
  arraysAvailable_slots_id arraysTrustedAvailable_slots_id natModStrict_slots_id
  natModAvailable_slots_id natShift_slots_id platform_slots_id usize_slots_id
  numericStrict_slots_id numericAvailable_slots_id
  string_selected_slots byteArray_selected_slots not_contains_filter not_contains_of_not_mem
  from FirTalos.Binary.LinkerStringRead
open private isHelper_of_simple residentBigNumeric_extName_eq from FirTalos.Binary.LinkerNatArith

private theorem forIn_list_check_ok {α ε : Type} (p : α → Bool) (err : α → ε) :
    ∀ (xs : List α),
      (forIn (m := Except ε) xs () (fun x _ =>
        if p x = true then pure (.yield ()) else throw (err x))) = .ok () →
      ∀ x ∈ xs, p x = true
  | [], _, _, hMem => nomatch hMem
  | a :: xs, hOk, x, hMem => by
    simp only [List.forIn_cons] at hOk
    cases hPa : p a with
    | false =>
      simp [hPa, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
    | true =>
      simp only [hPa, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hOk
      rcases List.mem_cons.mp hMem with rfl | hIn
      · exact hPa
      · exact forIn_list_check_ok p err xs hOk x hIn

private theorem checkPrerequisites_has_numeric {m : FwModule} {u : Unit}
    (ok : checkPrerequisites m = .ok u) {name : Name}
    (hMem : name ∈ ResidentNumeric.helperNames) :
    ∃ g ∈ m.functions, g.name = name := by
  cases u
  unfold checkPrerequisites at ok
  obtain ⟨u, hLoop, _⟩ := Linker.bind_ok ok
  cases u
  rw [← Array.forIn_toList] at hLoop
  have hLoop' :
      (forIn (m := Except ResidentString.LinkError) ResidentNumeric.helperNames.toList ()
        (fun x _ =>
          if (m.functions.any (·.name == x)) = true then pure (.yield ())
          else throw (.missingNumericHelper x))) = .ok () := by
    convert hLoop using 2
    funext x _
    cases m.functions.any (·.name == x) <;> rfl
  have hAny := forIn_list_check_ok (fun x => m.functions.any (·.name == x))
    ResidentString.LinkError.missingNumericHelper
    ResidentNumeric.helperNames.toList hLoop' name (Array.mem_toList_iff.mpr hMem)
  obtain ⟨g, hGMem, hGEq⟩ := Array.any_eq_true'.mp hAny
  exact ⟨g, hGMem, beq_iff_eq.mp hGEq⟩

open private internalizeSelected from Fir.Wasm.Emit.ResidentString in
/-- Unconditional postcondition of `ResidentString.internalizeSelected` — works whether or not
`String.ofList` is among `ds` (handling the optional `incrementOnce` and `unboxUInt32` pre-steps). -/
private theorem string_internalizeSelected_post_uncond {m out : FwModule} {ds : Array Name}
    (ok : internalizeSelected m ds false = .ok out) :
    ∃ (m2 : FwModule) (selectedExt : Array FwFunction),
      (∀ d, d ∉ ResidentScalarBox.externalDeclarations.toList →
        Slots d d m.functions m2.functions) ∧
      (∀ d, HasExtImport m2 d → HasExtImport m d) ∧
      (∀ name ∈ ResidentNumeric.helperNames, ∃ g ∈ m2.functions, g.name = name) ∧
      selectedExt = ResidentString.externalFunctions.filter
        (fun fn => (implementationHelperNames ds).contains fn.name) ∧
      out.functions = m2.functions.map (rewriteFunction ds) ++
        ResidentString.internalFunctions ++ selectedExt ∧
      out.imports = m2.imports.filter fun imp =>
        match imp.declaration? with
        | some decl => !ds.contains decl
        | none => true := by
  have hIncPost : ∀ m0,
      Post (fun m1 => (∀ d, Slots d d m0.functions m1.functions) ∧
        (∀ d, HasExtImport m1 d → HasExtImport m0 d))
        (ResidentReferenceCount.internalizeIncrements m0 false) := by
    intro m0 m1 hInc
    have hImp : ∀ d, HasExtImport m1 d → HasExtImport m0 d := by
      have hP : Post (fun r => ∀ d, HasExtImport r d → HasExtImport m0 d)
          (ResidentReferenceCount.internalizeIncrements m0 false) := by
        unfold ResidentReferenceCount.internalizeIncrements
        simp only [Bool.false_eq_true, ite_false]
        post
        intro d hd
        obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp hd
        rcases Array.mem_append.mp hMem with hRt | hFlt
        · obtain ⟨_, _, hEq⟩ := Array.mem_iff_getElem.mp hRt
          simp [Fir.Wasm.runtimeImport] at hEq
          rw [← hEq] at hDecl; simp [Fir.Wasm.Import.declaration?] at hDecl
        · exact Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hFlt).1, hDecl⟩
      exact hP m1 hInc
    exact ⟨fun d => inc_slots_id m0 m1 hInc, hImp⟩
  have hBoxPost : ∀ m1,
      Post (fun m2 => (∀ d, d ∉ ResidentScalarBox.externalDeclarations.toList →
          Slots d d m1.functions m2.functions) ∧
        (∀ d, HasExtImport m2 d → HasExtImport m1 d))
        (ResidentScalarBox.internalizeOperations m1 #[.unbox .uint32] false) := by
    intro m1 m2 hBox
    have hImp : ∀ d, HasExtImport m2 d → HasExtImport m1 d := by
      have hP : Post (fun r => ∀ d, HasExtImport r d → HasExtImport m1 d)
          (ResidentScalarBox.internalizeOperations m1 #[.unbox .uint32] false) := by
        unfold ResidentScalarBox.internalizeOperations
        simp only [Bool.false_eq_true, ite_false]
        post
        all_goals intro d hd
        all_goals
          obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp hd
          rcases Array.mem_append.mp hMem with hRt | hFlt
          · obtain ⟨_, _, hEq⟩ := Array.mem_iff_getElem.mp hRt
            simp [Fir.Wasm.runtimeImport] at hEq
            rw [← hEq] at hDecl; simp [Fir.Wasm.Import.declaration?] at hDecl
          · exact Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hFlt).1, hDecl⟩
      exact hP m2 hBox
    exact ⟨fun d hd => scalarBox_slots_id hd m1 #[.unbox .uint32] m2 hBox, hImp⟩
  have hMain : Post (fun out =>
      ∃ (m2 : FwModule) (selectedExt : Array FwFunction),
        (∀ d, d ∉ ResidentScalarBox.externalDeclarations.toList →
          Slots d d m.functions m2.functions) ∧
        (∀ d, HasExtImport m2 d → HasExtImport m d) ∧
        (∀ name ∈ ResidentNumeric.helperNames, ∃ g ∈ m2.functions, g.name = name) ∧
        selectedExt = ResidentString.externalFunctions.filter
          (fun fn => (implementationHelperNames ds).contains fn.name) ∧
        out.functions = m2.functions.map (rewriteFunction ds) ++
          ResidentString.internalFunctions ++ selectedExt ∧
        out.imports = m2.imports.filter fun imp =>
          match imp.declaration? with
          | some decl => !ds.contains decl
          | none => true)
      (internalizeSelected m ds false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      refine ⟨_, _, ?_, ?_, fun name hnm => checkPrerequisites_has_numeric (by assumption) hnm, rfl, rfl, rfl⟩
    all_goals first
      | exact fun d _ => Slots.refl d m.functions
      | exact fun _ h => h
      | exact fun d _ => (hIncPost m _ (CompiledAbi.mapError_ok (by assumption))).1 d
      | exact fun d hd => (hIncPost m _ (CompiledAbi.mapError_ok (by assumption))).2 d hd
      | exact fun d hd => (hBoxPost m _ (CompiledAbi.mapError_ok (by assumption))).1 d hd
      | exact fun d hd => (hBoxPost m _ (CompiledAbi.mapError_ok (by assumption))).2 d hd
      | (have hBoth : ∃ m1,
            Except.mapError (fun _ => ResidentString.LinkError.missingOwnershipHelper ResidentScalarBox.unboxUInt32Name)
              (ResidentScalarBox.internalizeOperations m1 #[.unbox .uint32] false) = .ok _ ∧
            Except.mapError (fun _ => ResidentString.LinkError.missingOwnershipHelper ResidentReferenceCount.incrementOnceName)
              (ResidentReferenceCount.internalizeIncrements m false) = .ok m1 :=
            ⟨_, by assumption, by assumption⟩
         obtain ⟨m1, h2, h1⟩ := hBoth
         obtain ⟨hS1, hI1⟩ := hIncPost m m1 (CompiledAbi.mapError_ok h1)
         obtain ⟨hS2, hI2⟩ := hBoxPost m1 _ (CompiledAbi.mapError_ok h2)
         first
           | exact fun d hd => (hS1 d).trans (hS2 d hd)
           | exact fun d hd => hI1 d (hI2 d hd))
  exact hMain out ok

private theorem string_rewriteFunction_slot (ds : Array Name) (d : Name) (f : FwFunction) :
    Slot d (if ds.contains d then ResidentString.externalName d else d) f (rewriteFunction ds f) := by
  intro cells
  refine ⟨⟨cells.name, fun i hi => ?_⟩, fun j l hj => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    obtain ⟨lbl, b, rfl⟩ := cells.blocks x hx
    exact ⟨lbl, b.map (rewriteInstruction ds), by rw [rewriteInstruction]⟩
  · simp only [rewriteFunction, List.getElem?_map, hj, Option.map_some, Option.some.injEq,
      rewriteInstruction, List.map_cons, List.map_nil]
    split <;> simp_all

private theorem string_rewriteFunctions_slots (ds : Array Name) (d : Name)
    (fs extra : Array FwFunction) :
    Slots d (if ds.contains d then ResidentString.externalName d else d)
      fs (fs.map (rewriteFunction ds) ++ extra) := by
  intro i f hf
  have hLt : i < fs.size := (Array.getElem?_eq_some_iff.mp hf).1
  have hAt : (fs.map (rewriteFunction ds) ++ extra)[i]? = some (rewriteFunction ds f) := by
    rw [Array.getElem?_append_left (by simp [hLt]), Array.getElem?_map, hf]; rfl
  exact ⟨rewriteFunction ds f, hAt, string_rewriteFunction_slot ds d f⟩

/-- Unconditional installation theorem for `ResidentString.internalizeAvailable` on ANY
`String.Pos.Raw.*` declaration (works with or without `String.ofList` imported). -/
theorem string_internalizeAvailable_uncond {m out : FwModule} {d : Name}
    (hPos : IsPosRawDecl d)
    (ok : applyStep false .stringOperationsAvailable m = .ok out) :
    (HasExtImport m d →
      Slots d (ResidentString.externalName d) m.functions out.functions ∧
      (∀ f ∈ ResidentString.internalFunctions, f ∈ out.functions) ∧
      (∀ f ∈ ResidentString.externalFunctions,
        f.name = ResidentString.externalName d → f ∈ out.functions) ∧
      (d = ``String.Pos.Raw.get → ResidentString.decodeCharFunction ∈ out.functions) ∧
      (d = ``String.Pos.Raw.next → ResidentString.nextFunction ∈ out.functions) ∧
      (d = ``String.Pos.Raw.extract → ResidentString.extractFunction ∈ out.functions) ∧
      (∀ name ∈ ResidentNumeric.helperNames, ∃ g ∈ out.functions, g.name = name)) ∧
    (¬ HasExtImport m d → Slots d d m.functions out.functions) := by
  have hAvail : ResidentString.availableExternalDeclarations.contains d = true := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotBox : d ∉ ResidentScalarBox.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  unfold ResidentString.internalizeAvailable at ok'; dsimp only at ok'
  set ds := ResidentString.availableExternalDeclarations.filter fun decl =>
    m.imports.any (·.declaration? == some decl)
  have hDsMem : ∀ x, ds.contains x = true ↔
      ResidentString.availableExternalDeclarations.contains x = true ∧
      HasExtImport m x := by
    intro x
    rw [Array.contains_iff_mem, Array.mem_filter, Array.contains_iff_mem]
    rfl
  split at ok'
  · next hEmpty =>
    cases ok'
    refine ⟨fun hImp => ?_, fun _ => Slots.refl d m.functions⟩
    have hIn : d ∈ ds := Array.contains_iff_mem.mp ((hDsMem d).mpr ⟨hAvail, hImp⟩)
    rw [Array.isEmpty_iff] at hEmpty; rw [hEmpty] at hIn; simp at hIn
  · obtain ⟨m2, selExt, hSlots2, _, hNum2, hSelEq, hFns, _⟩ :=
      string_internalizeSelected_post_uncond ok'
    have hAdd : ∀ (xs : Array Name) (y n : Name),
        xs.contains n = true → (Fir.Wasm.addUnique xs y).contains n = true := by
      intro xs y n h; unfold Fir.Wasm.addUnique; split
      · exact h
      · exact Array.contains_iff_mem.mpr (Array.mem_push_of_mem _ (Array.contains_iff_mem.mp h))
    have hAddIf : ∀ (c : Bool) (xs : Array Name) (y n : Name),
        xs.contains n = true → (if c = true then Fir.Wasm.addUnique xs y else xs).contains n = true := by
      intro c xs y n h; cases c
      · exact h
      · exact hAdd xs y n h
    have hAddSelf : ∀ (xs : Array Name) (y : Name),
        (Fir.Wasm.addUnique xs y).contains y = true := by
      intro xs y; unfold Fir.Wasm.addUnique; split
      · assumption
      · exact Array.contains_iff_mem.mpr Array.mem_push_self
    have hImpNames_has : ∀ n, (ds.map ResidentString.externalName).contains n = true →
        (implementationHelperNames ds).contains n = true := fun n hn => by
      unfold implementationHelperNames
      exact hAddIf _ _ _ _ (hAddIf _ _ _ _ (hAddIf _ _ _ _ (hAddIf _ _ _ _
        (hAddIf _ _ _ _ (hAddIf _ _ _ _ (hAddIf _ _ _ _ hn))))))
    constructor
    · intro hImp
      have hInDs : ds.contains d = true := (hDsMem d).mpr ⟨hAvail, hImp⟩
      have hSl := (hSlots2 d hNotBox).trans (by
        have h := string_rewriteFunctions_slots ds d m2.functions
          (ResidentString.internalFunctions ++ selExt)
        simp only [hInDs, ↓reduceIte, ← Array.append_assoc, ← hFns] at h
        exact h)
      refine ⟨hSl, fun f hf => ?_, fun f hf hfn => ?_, ?_, ?_, ?_, fun name hnm => ?_⟩
      · rw [hFns]; exact Array.mem_append_left _ (Array.mem_append_right _ hf)
      · rw [hFns]; apply Array.mem_append_right; rw [hSelEq]
        refine Array.mem_filter.mpr ⟨hf, ?_⟩
        rw [hfn]
        exact hImpNames_has _ (Array.contains_iff_mem.mpr
          (Array.mem_map_of_mem (Array.contains_iff_mem.mp hInDs)))
      · rintro rfl; rw [hFns]; apply Array.mem_append_right; rw [hSelEq]
        refine Array.mem_filter.mpr ⟨by simp [ResidentString.externalFunctions], ?_⟩
        unfold implementationHelperNames; simp only [hInDs, ↓reduceIte]; exact hAddSelf _ _
      · rintro rfl; rw [hFns]; apply Array.mem_append_right; rw [hSelEq]
        refine Array.mem_filter.mpr ⟨by simp [ResidentString.externalFunctions], ?_⟩
        unfold implementationHelperNames; apply hAddIf; apply hAddIf
        simp only [hInDs, Bool.or_true, ↓reduceIte]; exact hAddSelf _ _
      · rintro rfl; rw [hFns]; apply Array.mem_append_right; rw [hSelEq]
        refine Array.mem_filter.mpr ⟨by simp [ResidentString.externalFunctions], ?_⟩
        unfold implementationHelperNames; apply hAddIf
        simp only [hInDs, Bool.true_or, ↓reduceIte]; exact hAddSelf _ _
      · obtain ⟨g, hg, hgn⟩ := hNum2 name hnm
        refine ⟨rewriteFunction ds g, ?_, by simpa [rewriteFunction] using hgn⟩
        rw [hFns]
        exact Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_map_of_mem hg))
    · intro hNoImp
      have hNotInDs : ds.contains d = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hNoImp ((hDsMem d).mp h).2
      refine (hSlots2 d hNotBox).trans ?_
      have h := string_rewriteFunctions_slots ds d m2.functions
        (ResidentString.internalFunctions ++ selExt)
      simp only [hNotInDs, Bool.false_eq_true, ↓reduceIte, ← Array.append_assoc, ← hFns] at h
      exact h

open private internalizeSelected checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentByteArray in
/-- Every non-string light linker step leaves `String.Pos.Raw.*` call slots untouched. -/
theorem step_keeps_nonString {n : Name} (hPos : IsPosRawDecl n)
    {s : ResidentLinker.Step} (nc : s ≠ .cacheSets) (light : isTailCallStep s = false)
    (noStr : s ≠ .stringOperations) (noStrAv : s ≠ .stringOperationsAvailable) (m : FwModule) :
    Post (fun y => Slots n n m.functions y.functions) (applyStep false s m) := by
  have flat : ∀ str, n ≠ .str .anonymous str := fun str eq => hPos.not_flat ⟨str, eq⟩
  have notBox : n ∉ ResidentScalarBox.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notNum : n ∉ ResidentNumeric.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notArith : n ∉ ResidentNatArithmetic.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notFixed : n ∉ ResidentFixedWidth.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notHash : n ∉ ResidentHash.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notName : n ≠ ResidentName.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notFall : n ∉ ResidentFallback.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notFloat : n ∉ ResidentFloat.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notArr : n ∉ ResidentArray.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notArrAv : n ∉ ResidentArray.availableExternalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notMod : n ≠ ResidentNatMod.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notShift : n ≠ ResidentNatShift.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notLog2 : n ≠ ResidentNatShift.log2Declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notPlat : n ≠ ResidentPlatform.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notUSize : n ∉ ResidentUSize.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have notBA : n ∉ ResidentByteArray.externalDeclarations.toList := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have away {a : Array ResidentCallSite.Rewrite}
      (h : (a.any fun x => x.target == .declaration n) = false) :
      ∀ x ∈ a.toList, x.target ≠ .declaration n := fun x mem eq => by
    have hit : (a.any fun x => x.target == .declaration n) = true :=
      Array.any_eq_true'.mpr ⟨x, Array.mem_toList_iff.mp mem, beq_iff_eq.mpr eq⟩
    rw [h] at hit; cases hit
  have rtC := away (a := ResidentRuntime.callSiteRewrites) (by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel)
  have arithC := away (a := ResidentNatArithmetic.callSiteRewrites) (by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel)
  have arrC := away (a := ResidentArray.trustedCallSiteRewrites) (by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel)
  have shiftC := away (a := ResidentNatShift.callSiteRewrites) (by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel)
  have usizeC := away (a := ResidentUSize.callSiteRewrites) (by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel)
  cases s with
  | cacheSets => exact absurd rfl nc
  | directSelfTailCallsRequired => simp [isTailCallStep] at light
  | directSelfTailCallsAvailable => simp [isTailCallStep] at light
  | stringOperations => exact absurd rfl noStr
  | stringOperationsAvailable => exact absurd rfl noStrAv
  | getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id rtC m)
  | isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
  | getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
  | readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
  | closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
  | closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
  | allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
  | constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
  | immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
  | stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
  | partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
  | setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
  | tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
  | increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
  | releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
  | scalarBoxesAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id notBox m _)
  | numericStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id notNum m)
  | numericAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id notNum m)
  | bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id flat m)
  | natArithmeticAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natArith_slots_id notArith arithC m)
  | fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id notFixed m)
  | hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id notHash m)
  | nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id notName m)
  | fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id notFall m)
  | fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id notFall m)
  | floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id notFloat m)
  | floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id notFloat m)
  | arraysStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id notArr arrC m)
  | arraysTrustedStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id notArr arrC m)
  | arraysAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id notArrAv arrC m)
  | arraysTrustedAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id notArrAv arrC m)
  | natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id notMod m)
  | natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id notMod m)
  | natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id notShift notLog2 shiftC m)
  | platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id notPlat m)
  | usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id notUSize usizeC m)
  | byteArraysAvailable =>
    intro y hy
    unfold applyStep at hy; dsimp only at hy
    have hy := CompiledAbi.mapError_ok hy
    unfold ResidentByteArray.internalizeAvailable at hy; dsimp only at hy
    split at hy
    · cases hy; exact .refl _ _
    · have ⟨mid, first, sel⟩ : ∃ mid, Slots n n m.functions mid.functions ∧
          internalizeSelected mid
            (ResidentByteArray.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d))
            checkedCalls false = .ok y := by
        split at hy
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy; cases eq; exact ⟨m, .refl _ _, sel⟩
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy
          exact ⟨mid, scalarBox_slots_id notBox m #[.unbox .uint8] mid (CompiledAbi.mapError_ok eq), sel⟩
      have rows := byteArray_selected_slots (n := n) mid _ checkedCalls y sel
      rw [not_contains_filter notBA] at rows
      exact first.trans rows
  | byteArraysTrustedAvailable =>
    intro y hy
    unfold applyStep at hy; dsimp only at hy
    have hy := CompiledAbi.mapError_ok hy
    unfold ResidentByteArray.internalizeAvailableTrusted at hy; dsimp only at hy
    split at hy
    · cases hy; exact .refl _ _
    · have ⟨mid, first, sel⟩ : ∃ mid, Slots n n m.functions mid.functions ∧
          internalizeSelected mid
            (ResidentByteArray.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d))
            trustedCalls false = .ok y := by
        split at hy
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy; cases eq; exact ⟨m, .refl _ _, sel⟩
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy
          exact ⟨mid, scalarBox_slots_id notBox m #[.unbox .uint8] mid (CompiledAbi.mapError_ok eq), sel⟩
      have rows := byteArray_selected_slots (n := n) mid _ trustedCalls y sel
      rw [not_contains_filter notBA] at rows
      exact first.trans rows

/-! ### Import preservation across all linker steps -/

private theorem hasExtImport_of_runtime_filter_back {m : FwModule} {n : Name}
    {ops : Array RuntimeOp}
    (h : (ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)).any
      (·.declaration? == some n) = true) :
    HasExtImport m n := by
  obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
  rcases Array.mem_append.mp hMem with hRt | hFlt
  · obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp hRt
    simp only [Array.getElem_mapIdx, Fir.Wasm.runtimeImport] at hEq
    rw [← hEq] at hDecl; simp [Fir.Wasm.Import.declaration?] at hDecl
  · exact Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hFlt).1, hDecl⟩

private theorem hasExtImport_of_filter_back {m : FwModule} {n : Name} {p : Fir.Wasm.Import → Bool}
    (h : (m.imports.filter p).any (·.declaration? == some n) = true) : HasExtImport m n := by
  obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
  exact Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hMem).1, hDecl⟩

private theorem hasExtImport_of_notContains_filter {m : FwModule} {n : Name} {ds : Array Name}
    (hNot : ds.contains n = false) (h : HasExtImport m n) :
    (m.imports.filter fun imp => match imp.declaration? with
      | some decl => !ds.contains decl
      | none => true).any (·.declaration? == some n) = true := by
  obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
  have hEq : imp.declaration? = some n := beq_iff_eq.mp hDecl
  exact Array.any_eq_true'.mpr ⟨imp, Array.mem_filter.mpr ⟨hMem, by
    change (match imp.declaration? with | some decl => !ds.contains decl | none => true) = true
    rw [hEq]; dsimp only; rw [hNot]; rfl⟩, hDecl⟩

private theorem hasExtImport_of_runtime_u32_filter {m0 m1 : FwModule} {n : Name}
    {ops : Array RuntimeOp} {cond : Bool} (hNe : n ≠ `UInt32.decEq)
    (hEq : m1.imports = ops.mapIdx Fir.Wasm.runtimeImport ++
      m0.imports.filter (fun imp => imp.operation?.isNone && !(cond && imp.declaration? == some `UInt32.decEq))) :
    HasExtImport m1 n ↔ HasExtImport m0 n := by
  unfold HasExtImport; rw [hEq]
  constructor
  · intro h
    obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
    rcases Array.mem_append.mp hMem with hRt | hFlt
    · obtain ⟨_, _, hE⟩ := Array.mem_iff_getElem.mp hRt
      simp [Fir.Wasm.runtimeImport] at hE
      rw [← hE] at hDecl; simp [Fir.Wasm.Import.declaration?] at hDecl
    · exact Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hFlt).1, hDecl⟩
  · intro h
    obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
    have hD : imp.declaration? = some n := beq_iff_eq.mp hDecl
    have hOpNone : imp.operation?.isNone = true := by
      cases hK : imp.key <;> simp [Fir.Wasm.Import.declaration?, hK] at hD
      simp [Fir.Wasm.Import.operation?, hK]
    have hNotU : (imp.declaration? == some `UInt32.decEq) = false := by
      rw [hD, beq_eq_false_iff_ne]; intro hE; exact hNe (Option.some.inj hE)
    exact Array.any_eq_true'.mpr ⟨imp, Array.mem_append_right _
      (Array.mem_filter.mpr ⟨hMem, by simp [hOpNone, hNotU]⟩), hDecl⟩

open private internalizeSelected CallValidation from Fir.Wasm.Emit.ResidentByteArray in
private theorem byteArray_selected_imports_iff {n : Name} (m0 : FwModule) (ds : Array Name)
    (cv : CallValidation) (hN : ds.contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeSelected m0 ds cv false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]; post
  all_goals exact ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter hN⟩

open private internalizeSelected CallValidation checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentArray in
private theorem array_selected_imports_iff {n : Name} (m0 : FwModule) (ds : Array Name)
    (tr : CallValidation) (hN : ds.contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeSelected m0 ds tr false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]; post
  all_goals exact ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter hN⟩

open private internalizeSelected CallValidation checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentArray in
private theorem array_strict_imports_iff {n : Name} (m0 : FwModule)
    (hN : ResidentArray.externalDeclarations.contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (ResidentArray.internalize m0 false) :=
  array_selected_imports_iff m0 _ checkedCalls hN

open private internalizeSelected CallValidation checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentArray in
private theorem array_trustedStrict_imports_iff {n : Name} (m0 : FwModule)
    (hN : ResidentArray.externalDeclarations.contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (ResidentArray.internalizeTrusted m0 false) :=
  array_selected_imports_iff m0 _ trustedCalls hN

open private internalizeSelected CallValidation checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentArray in
private theorem array_available_imports_iff {n : Name} (m0 : FwModule)
    (hN : (ResidentArray.availableExternalDeclarations.filter fun d =>
      m0.imports.any (·.declaration? == some d)).contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (ResidentArray.internalizeAvailable m0 false) :=
  array_selected_imports_iff m0 _ checkedCalls hN

open private internalizeSelected CallValidation checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentArray in
private theorem array_trustedAvailable_imports_iff {n : Name} (m0 : FwModule)
    (hN : (ResidentArray.availableExternalDeclarations.filter fun d =>
      m0.imports.any (·.declaration? == some d)).contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (ResidentArray.internalizeAvailableTrusted m0 false) :=
  array_selected_imports_iff m0 _ trustedCalls hN

open private internalizeSelected from Fir.Wasm.Emit.ResidentFixedWidth in
private theorem fixedWidth_selected_imports_iff {n : Name} (m0 : FwModule) (ds : Array Name)
    (hN : ds.contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeSelected m0 ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]; post
  all_goals exact ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter hN⟩

open private internalizeSelected from Fir.Wasm.Emit.ResidentFallback in
private theorem fallback_selected_imports_iff {n : Name} (m0 : FwModule) (ds : Array Name)
    (hN : ds.contains n = false) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeSelected m0 ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]; post
  exact ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter hN⟩

open private installCacheAwareRewind from Fir.Wasm.Emit.ResidentCache in
private theorem cacheAwareRewind_imports (m0 : FwModule) (idx : Nat) :
    Post (fun m1 => m1.imports = m0.imports) (installCacheAwareRewind m0 idx) := by
  unfold installCacheAwareRewind; post

open private internalizeBindings from Fir.Wasm.Emit.ResidentMutation in
private theorem mutation_bindings_imports_iff {n : Name} (bs) (m0 : FwModule) :
    Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeBindings bs m0) := by
  unfold internalizeBindings; post
  exact ⟨hasExtImport_of_runtime_filter_back, hasExtImport_of_runtime_filter⟩

private theorem string_ensureHelpers_imports (m0 : FwModule) (ds : Array Name) :
    Post (fun m1 => m1.imports = m0.imports) (ResidentString.ensureHelpers m0 ds) := by
  unfold ResidentString.ensureHelpers; post

private theorem bigNumeric_imports_eq (m0 : FwModule) :
    Post (fun r => r.imports = m0.imports) (ResidentBigNumeric.internalize m0 false) := by
  unfold ResidentBigNumeric.internalize; simp only [Bool.false_eq_true, ite_false]; post

private theorem hasExtImport_of_pair_filter {m : FwModule} {n a b : Name} {ca cb : Bool}
    (hNa : n ≠ a) (hNb : n ≠ b) (h : HasExtImport m n) :
    (m.imports.filter fun imp =>
      ((!ca || imp.declaration? != some a) && (!cb || imp.declaration? != some b))).any
        (·.declaration? == some n) = true := by
  obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
  have hD : imp.declaration? = some n := beq_iff_eq.mp hDecl
  have hNeA : (imp.declaration? != some a) = true := by
    rw [hD, bne_iff_ne]; intro hE; exact hNa (Option.some.inj hE)
  have hNeB : (imp.declaration? != some b) = true := by
    rw [hD, bne_iff_ne]; intro hE; exact hNb (Option.some.inj hE)
  exact Array.any_eq_true'.mpr ⟨imp, Array.mem_filter.mpr ⟨hMem, by simp [hNeA, hNeB]⟩, hDecl⟩

open private internalizeOperationUnchecked internalizeOperationsUnchecked
  internalizeOperation internalizeOperationWithCallSiteRewrites validateInput validateOutput
  installClosureApplicationGlobals
  from Fir.Wasm.Emit.ResidentRuntime in
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral in
open private internalizeRuntime internalizeRuntimeOne from Fir.Wasm.Emit.ResidentFloat in
open private checkedCalls trustedCalls from Fir.Wasm.Emit.ResidentByteArray in
set_option maxHeartbeats 1600000 in
/-- Every non-string light step (including `.cacheSets`) preserves `HasExtImport · n` in BOTH
directions for all five `String.Pos.Raw.*` declarations; and `.stringOperationsAvailable`
never introduces a new external import (`HasExtImport out n → HasExtImport m n`). -/
theorem step_imports_posRaw {n : Name} (hPos : IsPosRawDecl n)
    {s : ResidentLinker.Step} (light : isTailCallStep s = false) (noStr : s ≠ .stringOperations)
    {m out : FwModule} (ok : applyStep false s m = .ok out) :
    (HasExtImport out n → HasExtImport m n) ∧
    (s ≠ .stringOperationsAvailable → HasExtImport m n → HasExtImport out n) := by
  have hNotGetObj : n ≠ ResidentRuntime.getObjTagNatDeclaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotU32 : n ≠ `UInt32.decEq := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotMod : n ≠ ResidentNatMod.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotShift : n ≠ ResidentNatShift.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotLog2 : n ≠ ResidentNatShift.log2Declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotPlat : n ≠ ResidentPlatform.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotName : n ≠ ResidentName.declaration := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotNum : ResidentNumeric.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotBox : ResidentScalarBox.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotArith : ResidentNatArithmetic.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotFixed : ResidentFixedWidth.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotHash : ResidentHash.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotFall : ResidentFallback.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotFloat : ResidentFloat.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotArr : ResidentArray.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotArrAv : ResidentArray.availableExternalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotUSize : ResidentUSize.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hNotBA : ResidentByteArray.externalDeclarations.contains n = false := by
    rcases hPos with (rfl | rfl) | (rfl | rfl | rfl) <;> decide +kernel
  have hFltNot : ∀ {a : Array Name} (p : Name → Bool), a.contains n = false → (a.filter p).contains n = false := by
    intro a p h; rw [Bool.eq_false_iff]; intro hm
    have := (Array.mem_filter.mp (Array.contains_iff_mem.mp hm)).1
    rw [Array.contains_iff_mem.mpr this] at h; cases h
  have hRtIff : ∀ {m0 m1 : FwModule} {ops : Array RuntimeOp},
      m1.imports = ops.mapIdx Fir.Wasm.runtimeImport ++ m0.imports.filter (·.operation?.isNone) →
      (HasExtImport m1 n ↔ HasExtImport m0 n) := by
    intro m0 m1 ops hEq
    unfold HasExtImport; rw [hEq]
    exact ⟨hasExtImport_of_runtime_filter_back, hasExtImport_of_runtime_filter⟩
  have hBoxIff : ∀ m0 ops,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (ResidentScalarBox.internalizeOperations m0 ops false) := by
    intro m0 ops
    unfold ResidentScalarBox.internalizeOperations; simp only [Bool.false_eq_true, ite_false]; post
    all_goals exact hasExtImport_of_runtime_u32_filter hNotU32 rfl
  have hOpUnchk : ∀ op nm fn m0,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeOperationUnchecked op nm fn m0) := by
    intro op nm fn m0; unfold internalizeOperationUnchecked; post
    all_goals exact hRtIff rfl
  have hOpsUnchk : ∀ bs m0,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeOperationsUnchecked bs m0) := by
    intro bs m0; unfold internalizeOperationsUnchecked; post
    all_goals first | exact Iff.rfl | exact hRtIff rfl
  have hLit : ∀ pred m0,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeMatching pred m0 false) := by
    intro pred m0; unfold internalizeMatching; simp only [Bool.false_eq_true, ite_false]; post
    exact hRtIff rfl
  have hBA := @byteArray_selected_imports_iff n
  have hFltRtOne : ∀ m0 op,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeRuntimeOne m0 op) := by
    intro m0 op; unfold internalizeRuntimeOne; post
    exact hRtIff rfl
  have hFltRt : ∀ m0,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeRuntime m0) := by
    intro m0 r hr
    unfold internalizeRuntime at hr
    rw [← Array.foldlM_toList] at hr
    generalize (m0.runtimeOperations.filter _).toList = ops at hr
    induction ops generalizing m0 with
    | nil => cases hr; exact Iff.rfl
    | cons op ops ih =>
      rw [List.foldlM_cons] at hr
      obtain ⟨mid, h1, h2⟩ := Linker.bind_ok hr
      exact (ih mid h2).trans (hFltRtOne m0 op mid h1)
  have hFlb := @fallback_selected_imports_iff n
  -- For non-string steps, prove `HasExtImport out n ↔ HasExtImport m n`.
  suffices h : (s = .stringOperationsAvailable → HasExtImport out n → HasExtImport m n) ∧
      (s ≠ .stringOperationsAvailable → (HasExtImport out n ↔ HasExtImport m n)) by
    by_cases hs : s = .stringOperationsAvailable
    · exact ⟨h.1 hs, fun hne => absurd hs hne⟩
    · exact ⟨(h.2 hs).mp, fun _ => (h.2 hs).mpr⟩
  cases s with
  | directSelfTailCallsRequired | directSelfTailCallsAvailable => simp [isTailCallStep] at light
  | stringOperations => exact absurd rfl noStr
  | stringOperationsAvailable =>
    refine ⟨fun _ hOut => ?_, fun hne => absurd rfl hne⟩
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentString.internalizeAvailable at ok'; dsimp only at ok'
    split at ok'
    · cases ok'; exact hOut
    · obtain ⟨m2, _, _, hI2, _, _, _, hImps⟩ := string_internalizeSelected_post_uncond ok'
      have hOut2 : HasExtImport m2 n := by
        unfold HasExtImport at hOut; rw [hImps] at hOut
        exact hasExtImport_of_filter_back hOut
      exact hI2 n hOut2
  | getTag =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentRuntime.internalizeGetTag m false) := by
      unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
        validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]; post
      have h := hOpUnchk _ _ _ _ _ ‹_›; exact h
    exact hP out (CompiledAbi.mapError_ok ok)
  | isShared =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentRuntime.internalizeIsShared m false) := by
      unfold ResidentRuntime.internalizeIsShared internalizeOperation
        validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]; post
      exact hOpUnchk _ _ _ _ _ ‹_›
    exact hP out (CompiledAbi.mapError_ok ok)
  | getObjTagNatAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentRuntime.internalizeGetObjTagNat m false) := by
      unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | exact ⟨hasExtImport_of_filter_back, hasExtImport_of_decl_filter hNotGetObj⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | readProjections =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentRuntime.internalizeReadProjections m false) := by
      unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]; post
      exact hOpsUnchk _ _ _ ‹_›
    exact hP out (CompiledAbi.mapError_ok ok)
  | closureProjections =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentRuntime.internalizeClosureProjections m false) := by
      unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]; post
      have h1 := hOpsUnchk _ _ _ ‹_›
      split at h1
      · simpa [installClosureApplicationGlobals, HasExtImport] using h1
      · exact h1
    exact hP out (CompiledAbi.mapError_ok ok)
  | closureMatches =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentRuntime.internalizeClosureMatches m false) := by
      unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]; post
      all_goals first | exact Iff.rfl | (have h := hOpsUnchk _ _ _ ‹_›; exact h)
    exact hP out (CompiledAbi.mapError_ok ok)
  | allocator =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post
      all_goals exact Iff.rfl
    exact hP out (CompiledAbi.mapError_ok ok)
  | constructors =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentConstructor.internalizeConstructors m false) := by
      unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]; post
      exact hRtIff rfl
    exact hP out (CompiledAbi.mapError_ok ok)
  | immediateNaturals =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact hLit _ _ out (CompiledAbi.mapError_ok ok)
  | stringLiterals =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact hLit _ _ out (CompiledAbi.mapError_ok ok)
  | partialApplications =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentClosureAllocation.internalizePartialApplications m false) := by
      unfold ResidentClosureAllocation.internalizePartialApplications
      simp only [Bool.false_eq_true, ite_false]; post
      exact hRtIff rfl
    exact hP out (CompiledAbi.mapError_ok ok)
  | setters =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentMutation.internalizeSetters m false) := by
      unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]; post
      exact mutation_bindings_imports_iff _ m _ ‹_›
    exact hP out (CompiledAbi.mapError_ok ok)
  | tagSetters =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentMutation.internalizeTagSetters m false) := by
      unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]; post
      exact mutation_bindings_imports_iff _ m _ ‹_›
    exact hP out (CompiledAbi.mapError_ok ok)
  | increments =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentReferenceCount.internalizeIncrements m false) := by
      unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]; post
      exact hRtIff rfl
    exact hP out (CompiledAbi.mapError_ok ok)
  | releases =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentRelease.internalizeReleases m false) := by
      unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]; post
      exact (hRtIff rfl).trans (hRtIff rfl)
    exact hP out (CompiledAbi.mapError_ok ok)
  | cacheSets =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentCache.internalizeCacheSets m false) := by
      unfold ResidentCache.internalizeCacheSets; simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | exact hRtIff rfl
        | (have hEq := cacheAwareRewind_imports _ _ _ ‹_›; exact hRtIff hEq)
    exact hP out (CompiledAbi.mapError_ok ok)
  | scalarBoxesAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact hBoxIff m _ out (CompiledAbi.mapError_ok ok)
  | numericStrict =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentNumeric.internalize m false) := by
      unfold ResidentNumeric.internalize; simp only [Bool.false_eq_true, ite_false]; post
      exact ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter hNotNum⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | numericAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentNumeric.internalizeAvailable m false) := by
      unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      exact ⟨hasExtImport_of_filter_back,
        hasExtImport_of_notContains_filter (hFltNot _ hNotNum)⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | bigNumeric =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hEq := bigNumeric_imports_eq m out (CompiledAbi.mapError_ok ok)
    simp only [HasExtImport, hEq]
  | natArithmeticAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentNatArithmetic.internalizeAvailable m false) := by
      unfold ResidentNatArithmetic.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | exact ⟨hasExtImport_of_filter_back,
            hasExtImport_of_notContains_filter (hFltNot _ hNotArith)⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | fixedWidthAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentFixedWidth.internalizeAvailable at ok'; dsimp only at ok'
    split at ok'
    · cases ok'; exact Iff.rfl
    · exact fixedWidth_selected_imports_iff m _ (hFltNot _ hNotFixed) out ok'
  | hashAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentHash.internalizeAvailable m false) := by
      unfold ResidentHash.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | exact ⟨hasExtImport_of_filter_back,
            hasExtImport_of_notContains_filter (hFltNot _ hNotHash)⟩
        | (have hEq := string_ensureHelpers_imports m _ _ (CompiledAbi.mapError_ok ‹_›)
           dsimp only at hEq
           exact ⟨fun h => by unfold HasExtImport at h ⊢; rw [← hEq]; exact hasExtImport_of_filter_back h,
             fun h => hasExtImport_of_notContains_filter (hFltNot _ hNotHash) (by unfold HasExtImport at h ⊢; rw [hEq]; exact h)⟩)
    exact hP out (CompiledAbi.mapError_ok ok)
  | nameAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentName.internalizeAvailable m false) := by
      unfold ResidentName.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | (have hEq := string_ensureHelpers_imports m _ _ (CompiledAbi.mapError_ok ‹_›)
           dsimp only at hEq
           exact ⟨fun h => by unfold HasExtImport at h ⊢; rw [← hEq]; exact hasExtImport_of_filter_back h,
             fun h => hasExtImport_of_decl_filter hNotName (by unfold HasExtImport at h ⊢; rw [hEq]; exact h)⟩)
    exact hP out (CompiledAbi.mapError_ok ok)
  | fallbacks =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact hFlb m _ hNotFall out (CompiledAbi.mapError_ok ok)
  | fallbacksAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentFallback.internalizeAvailable at ok'; dsimp only at ok'
    split at ok'
    · cases ok'; exact Iff.rfl
    · exact hFlb m _ (hFltNot _ hNotFall) out ok'
  | floatStrict =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentFloat.internalize m false) := by
      unfold ResidentFloat.internalize; simp only [Bool.false_eq_true, ite_false]; post
      have hMid := hFltRt m _ ‹_›
      exact Iff.trans ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter hNotFloat⟩ hMid
    exact hP out (CompiledAbi.mapError_ok ok)
  | floatAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | (have hMid := hFltRt m _ ‹_›
           exact Iff.trans ⟨hasExtImport_of_filter_back,
             hasExtImport_of_notContains_filter (hFltNot _ hNotFloat)⟩ hMid)
    exact hP out (CompiledAbi.mapError_ok ok)
  | arraysStrict =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact array_strict_imports_iff m hNotArr out (CompiledAbi.mapError_ok ok)
  | arraysTrustedStrict =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact array_trustedStrict_imports_iff m hNotArr out (CompiledAbi.mapError_ok ok)
  | arraysAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact array_available_imports_iff m (hFltNot _ hNotArrAv) out (CompiledAbi.mapError_ok ok)
  | arraysTrustedAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    exact array_trustedAvailable_imports_iff m (hFltNot _ hNotArrAv) out (CompiledAbi.mapError_ok ok)
  | natModStrict =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentNatMod.internalize m false) := by
      unfold ResidentNatMod.internalize; simp only [Bool.false_eq_true, ite_false]; post
      exact ⟨hasExtImport_of_filter_back, hasExtImport_of_decl_filter hNotMod⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | natModAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentNatMod.internalizeAvailable m false) := by
      unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
      simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | exact ⟨hasExtImport_of_filter_back, hasExtImport_of_decl_filter hNotMod⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | natShiftAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentNatShift.internalizeAvailable m false) := by
      unfold ResidentNatShift.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | exact ⟨hasExtImport_of_filter_back, hasExtImport_of_pair_filter hNotShift hNotLog2⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | platformAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentPlatform.internalizeAvailable m false) := by
      unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
      simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | exact ⟨hasExtImport_of_filter_back, hasExtImport_of_decl_filter hNotPlat⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | usizeAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentUSize.internalizeAvailable m false) := by
      unfold ResidentUSize.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      all_goals exact ⟨hasExtImport_of_filter_back,
        hasExtImport_of_notContains_filter (hFltNot _ hNotUSize)⟩
    exact hP out (CompiledAbi.mapError_ok ok)
  | byteArraysAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentByteArray.internalizeAvailable at ok'; dsimp only at ok'
    split at ok'
    · cases ok'; exact Iff.rfl
    · split at ok'
      · obtain ⟨mid, hm, sel⟩ := Linker.bind_ok ok'; cases hm
        exact hBA m _ checkedCalls (hFltNot _ hNotBA) out sel
      · obtain ⟨mid, hm, sel⟩ := Linker.bind_ok ok'
        exact (hBA mid _ checkedCalls (hFltNot _ hNotBA) out sel).trans
          (hBoxIff m #[.unbox .uint8] mid (CompiledAbi.mapError_ok hm))
  | byteArraysTrustedAvailable =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'; dsimp only at ok'
    split at ok'
    · cases ok'; exact Iff.rfl
    · split at ok'
      · obtain ⟨mid, hm, sel⟩ := Linker.bind_ok ok'; cases hm
        exact hBA m _ trustedCalls (hFltNot _ hNotBA) out sel
      · obtain ⟨mid, hm, sel⟩ := Linker.bind_ok ok'
        exact (hBA mid _ trustedCalls (hFltNot _ hNotBA) out sel).trans
          (hBoxIff m #[.unbox .uint8] mid (CompiledAbi.mapError_ok hm))

/-! ### Step ordering and `Names` / `Real` invariants for `String.Pos.Raw.*` -/

/-- Step ordering required for `String.Pos.Raw.*`:
no `.stringOperations`, `.numericAvailable` precedes `.bigNumeric`, and `.bigNumeric` precedes
`.stringOperationsAvailable`. -/
def StringStepsOrdered : List ResidentLinker.Step → Prop
  | [] => True
  | s :: ss =>
    s ≠ .stringOperations ∧
    (s = .bigNumeric → .numericAvailable ∉ ss) ∧
    (s = .stringOperationsAvailable → .numericAvailable ∉ ss ∧ .bigNumeric ∉ ss) ∧
    StringStepsOrdered ss

theorem StringStepsOrdered.suffix {ss : List ResidentLinker.Step} :
    ∀ {xs}, StringStepsOrdered (xs ++ ss) → StringStepsOrdered ss
  | [], h => h
  | _ :: xs, h => StringStepsOrdered.suffix (xs := xs) h.2.2.2

theorem StringStepsOrdered.noStr {ss : List ResidentLinker.Step} :
    StringStepsOrdered ss → ∀ s ∈ ss, s ≠ .stringOperations := by
  induction ss with
  | nil => intro _ _ hm; cases hm
  | cons x xs ih =>
    intro h s hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact ih h.2.2.2 s hm'

structure StringOrder (ss : List ResidentLinker.Step) : Prop where
  ord : StringStepsOrdered ss

theorem stringOrder_invariant : PlanInvariant (fun ss _ => StringOrder ss) where
  probe h := h
  step _ h _ := ⟨h.ord.2.2.2⟩
  tails _ _ h := ⟨h.ord.2.2.2⟩
  plan _ h _ := ⟨h.ord.suffix⟩

theorem policy_stringOrder (art : BinaryArtifact) (entries : Array Name) :
    StringOrder (Linker.artifactFrontPolicy art entries).steps.toList := by
  constructor
  simp only [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
    Array.toList_append, Array.toList_filter]
  cases getTag : (prepare art.source).runtimeOperations.contains .getTag <;>
    cases shared : (prepare art.source).runtimeOperations.contains .isShared <;>
      simp_all [List.filter, ResidentLinker.closedApplicationFamilySteps, StringStepsOrdered]

/-- `.numericAvailable` installs `numReadHelpers` unconditionally. -/
private theorem numericAvailable_installs_numRead {m out : FwModule}
    (ok : applyStep false .numericAvailable m = .ok out) :
    Has out.functions numReadHelpers := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  have hP : Post (fun r => ∀ f ∈ ResidentNumeric.internalFunctions, f ∈ r.functions)
      (ResidentNumeric.internalizeAvailable m false) := by
    unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
    intro f hf; exact Array.mem_append_left _ (Array.mem_append_right _ hf)
  have hAll := hP out ok'
  intro f hf
  simp only [numReadHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨_, hAll _ (by simp [ResidentNumeric.internalFunctions]), .refl _⟩

/-- `.bigNumeric` installs `bigPosAllHelpers` (and hence `bigPosReadHelpers`) unconditionally. -/
private theorem bigNumeric_installs_bigPosAll {m out : FwModule}
    (ok : applyStep false .bigNumeric m = .ok out) :
    Has out.functions bigPosAllHelpers := by
  have ⟨hInt, hExt⟩ := LinkerNatArith.bigNumeric_step_installs_all ok
  intro f hf
  simp only [bigPosAllHelpers, bigPosReadHelpers, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions,
      ResidentBigNumeric.validationAndAccessFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions,
      ResidentBigNumeric.validationAndAccessFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions,
      ResidentBigNumeric.validationAndAccessFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions,
      ResidentBigNumeric.validationAndAccessFunctions]), .refl _⟩
  · exact ⟨_, hInt _ (by simp [ResidentBigNumeric.internalFunctions,
      ResidentBigNumeric.validationAndAccessFunctions]), .refl _⟩
  · exact ⟨_, hExt _ (by simp [ResidentBigNumeric.externalFunctions]), .refl _⟩
  · exact ⟨_, hExt _ (by simp [ResidentBigNumeric.externalFunctions]), .refl _⟩

private theorem bigPosAllHelpers_real :
    ∀ f ∈ bigPosAllHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [bigPosAllHelpers, bigPosReadHelpers, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨stringPosRawReadGroup_nonempty _ (by simp [stringPosRawReadGroup]),
      stringPosRawReadGroup_isHelper _ (by simp [stringPosRawReadGroup])⟩
  · exact ⟨stringPosRawReadGroup_nonempty _ (by simp [stringPosRawReadGroup]),
      stringPosRawReadGroup_isHelper _ (by simp [stringPosRawReadGroup])⟩
  · exact ⟨stringPosRawReadGroup_nonempty _ (by simp [stringPosRawReadGroup]),
      stringPosRawReadGroup_isHelper _ (by simp [stringPosRawReadGroup])⟩
  · exact ⟨stringPosRawReadGroup_nonempty _ (by simp [stringPosRawReadGroup]),
      stringPosRawReadGroup_isHelper _ (by simp [stringPosRawReadGroup])⟩
  · exact ⟨stringPosRawReadGroup_nonempty _ (by simp [stringPosRawReadGroup]),
      stringPosRawReadGroup_isHelper _ (by simp [stringPosRawReadGroup])⟩
  · refine ⟨by decide, ?_⟩
    have hN : ResidentBigNumeric.natAddFunction.name = Name.mkSimple "fir_big_ext_Nat_add" :=
      residentBigNumeric_extName_eq "Nat" "add" "Nat_add"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hN]; exact isHelper_of_simple _ (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    have hN : ResidentBigNumeric.natSubFunction.name = Name.mkSimple "fir_big_ext_Nat_sub" :=
      residentBigNumeric_extName_eq "Nat" "sub" "Nat_sub"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hN]; exact isHelper_of_simple _ (by decide) (by decide)

private theorem steps_bigPosNames : ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
    (∀ s ∈ xs, isTailCallStep s = false) → .bigNumeric ∈ xs →
    applySteps false xs m = .ok p →
    HasNames p.functions bigPosAllHelpers
  | [], _, _, _, hm, _ => nomatch hm
  | s :: xs, m, p, plain, hm, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    have plainRest : ∀ t ∈ xs, isTailCallStep t = false :=
      fun t ht => plain t (List.mem_cons_of_mem _ ht)
    by_cases hs : s = .bigNumeric
    · subst hs
      have hHas := hasNames_of_has (bigNumeric_installs_bigPosAll first)
      have hTr := steps_track (W := fun _ => False) xs
        (fun t ht => ⟨plainRest t ht, fun _ h => h.elim⟩) a p rest
      exact hasNames_of_names hHas hTr.names
    · have hm' : .bigNumeric ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hs)
      exact steps_bigPosNames plainRest hm' rest

private theorem steps_numRead_has : ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
    (∀ s ∈ xs, isTailCallStep s = false) → .numericAvailable ∈ xs →
    applySteps false xs m = .ok p →
    Has p.functions numReadHelpers
  | [], _, _, _, hm, _ => nomatch hm
  | s :: xs, m, p, plain, hm, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    have plainRest : ∀ t ∈ xs, isTailCallStep t = false :=
      fun t ht => plain t (List.mem_cons_of_mem _ ht)
    by_cases hs : s = .numericAvailable
    · subst hs
      have hHas := numericAvailable_installs_numRead first
      exact hHas.stay numReadHelpers_group (HelperStays.steps xs a p rest)
    · have hm' : .numericAvailable ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hs)
      exact steps_numRead_has plainRest hm' rest

private theorem steps_bigPosRead_has : ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
    (∀ s ∈ xs, isTailCallStep s = false) → .bigNumeric ∈ xs →
    applySteps false xs m = .ok p →
    Has p.functions bigPosReadHelpers
  | [], _, _, _, hm, _ => nomatch hm
  | s :: xs, m, p, plain, hm, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    have plainRest : ∀ t ∈ xs, isTailCallStep t = false :=
      fun t ht => plain t (List.mem_cons_of_mem _ ht)
    by_cases hs : s = .bigNumeric
    · subst hs
      have hHas : Has a.functions bigPosReadHelpers := fun f hf =>
        bigNumeric_installs_bigPosAll first f (List.mem_append_left _ hf)
      exact hHas.stay bigPosReadHelpers_group (HelperStays.steps xs a p rest)
    · have hm' : .bigNumeric ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hs)
      exact steps_bigPosRead_has plainRest hm' rest

/-- `BigPosNamesReady ss m`: either `.bigNumeric` is still ahead in `ss`, or all 7
`bigPosAllHelpers` names are already present in `m.functions`. -/
def BigPosNamesReady (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  .bigNumeric ∈ ss ∨ HasNames m.functions bigPosAllHelpers

private theorem bigPosNamesReady_invariant : PlanInvariant BigPosNamesReady where
  probe h := h.imp id fun has f mem => by
    obtain ⟨g, hg, hName⟩ := has f mem
    simp only [probeModule]
    exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem hg), hName⟩
  step {s ss m out} plain h ok := by
    cases s with
    | bigNumeric => exact .inr (hasNames_of_has (bigNumeric_installs_bigPosAll ok))
    | _ =>
      rcases h with hMem | hHas
      · exact .inl ((List.mem_cons.mp hMem).resolve_left (by intro hEq; cases hEq))
      · have hTr := step_track (W := fun _ => False) plain (fun _ h => h.elim) m out ok
        exact .inr (hasNames_of_names hHas hTr.names)
  tails {s ss m} n tail h := by
    rcases h with hMem | hHas
    · rcases List.mem_cons.mp hMem with rfl | hMem'
      · simp [isTailCallStep] at tail
      · exact .inl hMem'
    · refine .inr fun f mem => ?_
      obtain ⟨g, hGMem, hName⟩ := hHas f mem
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls; dsimp only
      by_cases hIdx : i < n
      · refine ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hName⟩
      · refine ⟨(TailCall.rewriteFunction g).1,
          Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
          (tailCall_rewriteFunction_name g).trans hName⟩
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h; exact h
    · rcases h with hMem | hHas
      · rcases List.mem_append.mp hMem with hInXs | hInSs
        · have hN := steps_bigPosNames (fun s ms => plain s (Array.mem_toList_iff.mp ms))
            hInXs r.steps
          -- Wait: `steps_bigPosNames` gives `HasNames p.functions bigPosAllHelpers`, and every
          -- function in `bigPosAllHelpers` was installed by `.bigNumeric` with non-empty body
          -- and `isHelper = true`, so it lives in `p.functions.extract (m.functions.size + 1) ...`
          -- — OR simply: `.bigNumeric` installs `Has` (not just `HasNames`), and `plan_new`
          -- copies all new functions! Let's prove `HasNames out.functions bigPosAllHelpers` directly.
          have hStep : ∀ {ys : List ResidentLinker.Step} {a b : FwModule},
              (∀ t ∈ ys, isTailCallStep t = false) → .bigNumeric ∈ ys →
              applySteps false ys a = .ok b →
              ∀ f ∈ bigPosAllHelpers, ∃ g ∈ b.functions, g.name = f.name ∧ g.body ≠ [] := by
            intro ys
            induction ys with
            | nil => intro _ _ _ hm; cases hm
            | cons t ts ih =>
              intro a b pl hm run
              rw [applySteps] at run
              obtain ⟨mid, h1, h2⟩ := Linker.bind_ok run
              have pl' : ∀ u ∈ ts, isTailCallStep u = false := fun u hu => pl u (List.mem_cons_of_mem _ hu)
              by_cases ht : t = .bigNumeric
              · subst ht
                have hAll := bigNumeric_installs_bigPosAll h1
                have hTr := steps_track (W := fun _ => False) ts
                  (fun u hu => ⟨pl' u hu, fun _ h => h.elim⟩) mid b h2
                intro f hf
                obtain ⟨g, hg, hSame⟩ := hAll f hf
                have hGne : g.body ≠ [] := hSame.body ▸ (bigPosAllHelpers_real f hf).1
                -- Use `step_track` on `Settled` OR `plan_new`? Wait: `bigPosAllHelpers` includes
                -- `natAddFunction` and `natSubFunction`, which ARE `Settled`!
                have hSet : Settled g := by
                  have hFSet : Settled f := by
                    simp only [bigPosAllHelpers, bigPosReadHelpers, List.cons_append, List.nil_append,
                      List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact (stringPosRawReadGroup_group _ (by simp [stringPosRawReadGroup])).1
                    · exact (stringPosRawReadGroup_group _ (by simp [stringPosRawReadGroup])).1
                    · exact (stringPosRawReadGroup_group _ (by simp [stringPosRawReadGroup])).1
                    · exact (stringPosRawReadGroup_group _ (by simp [stringPosRawReadGroup])).1
                    · exact (stringPosRawReadGroup_group _ (by simp [stringPosRawReadGroup])).1
                    · exact (LinkerNatArith.natAddHelpers_invariants _ (by simp [LinkerNatArith.natAddHelpers])).settled
                    · exact (LinkerNatArith.natSubHelpers_invariants _ (by simp [LinkerNatArith.natSubHelpers])).settled
                  exact hSame.settled hFSet
                obtain ⟨k, hk, hKSame⟩ := hTr.stay g hg hSet
                exact ⟨k, hk, hKSame.name.trans hSame.name, hKSame.body ▸ hGne⟩
              · exact ih pl' ((List.mem_cons.mp hm).resolve_left (Ne.symm ht)) h2
          have hP := hStep (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hInXs r.steps
          refine .inr fun f hf => ?_
          obtain ⟨g, hg, hgn, hgne⟩ := hP f hf
          obtain ⟨outFns, _, hEq⟩ := r.functions
          obtain ⟨i, hlt, rfl⟩ := Array.mem_iff_getElem.mp hg
          have hBig : m.functions.size + 1 ≤ i := by
            rcases Nat.lt_trichotomy i m.functions.size with hSm | rfl | hBg
            · have hHdr := r.headers i hSm
              rw [getElem!_pos p.functions i hlt] at hHdr
              exact absurd hHdr hgne
            · have hPrb := r.probe
              rw [getElem!_pos p.functions _ hlt] at hPrb
              have hHlp := (bigPosAllHelpers_real f hf).2
              rw [← hgn, hPrb] at hHlp
              exact absurd hHlp (by decide +kernel)
            · exact hBg
          refine ⟨p.functions[i], ?_, hgn⟩
          rw [hEq]
          refine Array.mem_append_right _ (Array.mem_iff_getElem.mpr
            ⟨i - (m.functions.size + 1), by simp; omega, ?_⟩)
          rw [Array.getElem_extract]; congr 1; omega
        · exact .inl hInSs
      · exact .inr (plan_hasNames_of_old r hHas)

private theorem applyPersistentPlan_extImport_iff {xs : Array ResidentLinker.Step}
    {m out : FwModule} {n : Name}
    (ok : applyPersistentPlan xs m = .ok out) :
    (out = m) ∨ ∃ p, applySteps false xs.toList (probeModule m) = .ok p ∧
      (HasExtImport out n ↔ HasExtImport p n) := by
  have hP : Post (fun out =>
      (out = m) ∨ ∃ p, applySteps false xs.toList (probeModule m) = .ok p ∧
        (HasExtImport out n ↔ HasExtImport p n))
      (applyPersistentPlan xs m) := by
    unfold applyPersistentPlan
    post
    all_goals first
      | exact .inl rfl
      | exact .inr ⟨_, ‹_›, ⟨hasExtImport_of_runtime_filter_back, hasExtImport_of_runtime_filter⟩⟩
  exact hP out ok

/-- `PlanInvariant` tracking that `HasExtImport m d → HasExtImport source d` for all 5
`String.Pos.Raw.*` declarations (combined with `StringOrder`). -/
def ImportsSub (source : FwModule) (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  StringOrder ss ∧ ∀ d, IsPosRawDecl d → HasExtImport m d → HasExtImport source d

private theorem steps_imports_back {xs : List ResidentLinker.Step} {m out : FwModule} {d : Name}
    (hPos : IsPosRawDecl d) (plain : ∀ s ∈ xs, isTailCallStep s = false)
    (noStr : ∀ s ∈ xs, s ≠ .stringOperations)
    (ok : applySteps false xs m = .ok out) :
    HasExtImport out d → HasExtImport m d := by
  induction xs generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact id
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := Linker.bind_ok ok
    intro hOut
    have hA := ih (fun t ht => plain t (List.mem_cons_of_mem _ ht))
      (fun t ht => noStr t (List.mem_cons_of_mem _ ht)) rest hOut
    exact (step_imports_posRaw hPos (plain s (by simp)) (noStr s (by simp)) first).1 hA

private theorem importsSub_invariant (source : FwModule) : PlanInvariant (ImportsSub source) where
  probe h := h
  step {s ss m out} plain h ok :=
    ⟨stringOrder_invariant.step plain h.1 ok, fun d hd hOut =>
      h.2 d hd ((step_imports_posRaw hd plain h.1.ord.1 ok).1 hOut)⟩
  tails _ _ h := ⟨⟨h.1.ord.2.2.2⟩, h.2⟩
  plan {xs ss m out} plain h ok := by
    refine ⟨⟨h.1.ord.suffix⟩, fun d hd hOut => ?_⟩
    rcases applyPersistentPlan_extImport_iff (n := d) ok with rfl | ⟨p, hSteps, hIff⟩
    · exact h.2 d hd hOut
    · have hNoStr : ∀ s ∈ xs.toList, s ≠ .stringOperations := fun s hs =>
        h.1.ord.noStr s (List.mem_append_left _ hs)
      have hImpP : HasExtImport p d := hIff.mp hOut
      have hImpM : HasExtImport m d :=
        steps_imports_back (m := probeModule m) hd (fun s hs => plain s (Array.mem_toList_iff.mp hs)) hNoStr hSteps hImpP
      exact h.2 d hd hImpM

/-- Complete `Names` invariant for all five `String.Pos.Raw.*` declarations. -/
def NamesInv (source : FwModule) (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  ImportsSub source ss m ∧ BigPosNamesReady ss m

theorem namesInv_invariant (source : FwModule) : PlanInvariant (NamesInv source) :=
  (importsSub_invariant source).and bigPosNamesReady_invariant

/-- `RunInvariant` for `numReadHelpers` (installed by `.numericAvailable`). -/
def NumReadReady (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  .numericAvailable ∈ ss ∨ Has m.functions numReadHelpers

private theorem numReadReady_runInvariant : RunInvariant NumReadReady where
  cache {ss m out} h ok := by
    rcases h with hMem | hHas
    · exact .inl ((List.mem_cons.mp hMem).resolve_left (by intro hEq; cases hEq))
    · have hTr := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
      exact .inr (has_of_stay hHas (fun f hf => (numReadHelpers_group f hf).1) hTr.stay)
  tails {s ss m} n tail h := by
    rcases h with hMem | hHas
    · rcases List.mem_cons.mp hMem with rfl | hMem'
      · simp [isTailCallStep] at tail
      · exact .inl hMem'
    · refine .inr fun f mem => ?_
      obtain ⟨g, hGMem, hSame⟩ := hHas f mem
      have hGSet := hSame.settled (numReadHelpers_group f mem).1
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls; dsimp only
      by_cases hIdx : i < n
      · exact ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hSame⟩
      · exact ⟨(TailCall.rewriteFunction g).1,
          Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
          hSame.trans (tail_same g hGSet)⟩
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h; exact h
    · rcases h with hMem | hHas
      · rcases List.mem_append.mp hMem with hInXs | hInSs
        · have hP := steps_numRead_has (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hInXs r.steps
          exact .inr (plan_new r hP fun f hf =>
            ⟨stringPosRawReadGroup_nonempty f (numReadHelpers_sub f hf),
             stringPosRawReadGroup_isHelper f (numReadHelpers_sub f hf)⟩)
        · exact .inl hInSs
      · exact .inr (plan_function r hHas numReadHelpers_group)

/-- `RunInvariant` for `bigPosReadHelpers` (installed by `.bigNumeric`). -/
def BigPosReadReady (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  .bigNumeric ∈ ss ∨ Has m.functions bigPosReadHelpers

private theorem bigPosReadReady_runInvariant : RunInvariant BigPosReadReady where
  cache {ss m out} h ok := by
    rcases h with hMem | hHas
    · exact .inl ((List.mem_cons.mp hMem).resolve_left (by intro hEq; cases hEq))
    · have hTr := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
      exact .inr (has_of_stay hHas (fun f hf => (bigPosReadHelpers_group f hf).1) hTr.stay)
  tails {s ss m} n tail h := by
    rcases h with hMem | hHas
    · rcases List.mem_cons.mp hMem with rfl | hMem'
      · simp [isTailCallStep] at tail
      · exact .inl hMem'
    · refine .inr fun f mem => ?_
      obtain ⟨g, hGMem, hSame⟩ := hHas f mem
      have hGSet := hSame.settled (bigPosReadHelpers_group f mem).1
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls; dsimp only
      by_cases hIdx : i < n
      · exact ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hSame⟩
      · exact ⟨(TailCall.rewriteFunction g).1,
          Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
          hSame.trans (tail_same g hGSet)⟩
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h; exact h
    · rcases h with hMem | hHas
      · rcases List.mem_append.mp hMem with hInXs | hInSs
        · have hP := steps_bigPosRead_has (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hInXs r.steps
          exact .inr (plan_new r hP fun f hf =>
            ⟨stringPosRawReadGroup_nonempty f (bigPosReadHelpers_sub f hf),
             stringPosRawReadGroup_isHelper f (bigPosReadHelpers_sub f hf)⟩)
        · exact .inl hInSs
      · exact .inr (plan_function r hHas bigPosReadHelpers_group)

/-- String-side helper group installed by `.stringOperationsAvailable` for each read op. -/
def stringReadDeps (d : Name) : List FwFunction :=
  if d = ``String.Pos.Raw.get then rawGetStringDeps else rawIsValidStringDeps

/-- Full closed helper group for each read op (`rawGetGroup` / `rawIsValidGroup`). -/
def readGroup (d : Name) : List FwFunction :=
  if d = ``String.Pos.Raw.get then rawGetGroup else rawIsValidGroup

private theorem stringReadDeps_sub_readGroup {d : Name} (h : IsPosRawReadDecl d) :
    ∀ f ∈ stringReadDeps d, f ∈ readGroup d := by
  rcases h with rfl | rfl
  · intro f hf
    simp only [stringReadDeps, readGroup, ↓reduceIte, rawGetGroup] at hf ⊢
    exact List.mem_append_left _ (List.mem_append_left _ hf)
  · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
    intro f hf
    simp only [stringReadDeps, readGroup, hNe, ↓reduceIte, rawIsValidGroup] at hf ⊢
    exact List.mem_append_left _ (List.mem_append_left _ hf)

private theorem steps_stringRead_has {d : Name} (hRead : IsPosRawReadDecl d) :
    ∀ {xs : List ResidentLinker.Step} {m p : FwModule},
      (∀ s ∈ xs, isTailCallStep s = false) →
      (∀ s ∈ xs, s ≠ .stringOperations) →
      .stringOperationsAvailable ∈ xs →
      HasExtImport m d →
      applySteps false xs m = .ok p →
      Has p.functions (stringReadDeps d)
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
      obtain ⟨_, hInt, hExt, hDec, _, _, _⟩ :=
        (string_internalizeAvailable_uncond (.inl hRead) first).1 hImp
      have hHasA : Has a.functions (stringReadDeps d) := by
        rcases hRead with rfl | rfl
        · intro f hf
          simp only [stringReadDeps, ↓reduceIte, rawGetStringDeps,
            List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
          · exact ⟨_, hDec rfl, .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
        · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
          intro f hf
          simp only [stringReadDeps, hNe, ↓reduceIte, rawIsValidStringDeps,
            List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
          · exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
      have hTr := steps_track (W := fun _ => False) xs
        (fun t ht => ⟨plainRest t ht, fun _ h => h.elim⟩) a p rest
      refine has_of_stay hHasA ?_ hTr.stay
      intro f hf
      have hSub : f ∈ stringPosRawReadGroup := by
        rcases hRead with rfl | rfl
        · exact rawGetGroup_sub f (stringReadDeps_sub_readGroup (.inl rfl) f hf)
        · exact rawIsValidGroup_sub f (stringReadDeps_sub_readGroup (.inr rfl) f hf)
      exact (stringPosRawReadGroup_group f hSub).1
    · have hm' : .stringOperationsAvailable ∈ xs :=
        (List.mem_cons.mp hm).resolve_left (Ne.symm hs)
      have hImpA : HasExtImport a d :=
        (step_imports_posRaw (.inl hRead) (plain s (by simp)) (noStr s (by simp)) first).2 hs hImp
      exact steps_stringRead_has hRead plainRest noStrRest hm' hImpA rest

/-- Combined `RunInvariant` for `String.Pos.Raw.get` and `String.Pos.Raw.isValid`:
tracks `StringOrder`, `NumReadReady`, `BigPosReadReady`, and once `.stringOperationsAvailable`
runs on an imported read op `d`, tracks `Has m.functions (readGroup d)` through all remaining
steps! -/
def ReadReal (source : FwModule) (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  StringOrder ss ∧
  NumReadReady ss m ∧
  BigPosReadReady ss m ∧
  ∀ d, IsPosRawReadDecl d → HasExtImport source d →
    (.stringOperationsAvailable ∈ ss ∧ HasExtImport m d) ∨ Has m.functions (readGroup d)

private theorem readGroup_of_parts {d : Name} (hRead : IsPosRawReadDecl d) {fns : Array FwFunction}
    (hNum : Has fns numReadHelpers) (hBig : Has fns bigPosReadHelpers)
    (hStr : Has fns (stringReadDeps d)) :
    Has fns (readGroup d) := by
  rcases hRead with rfl | rfl
  · intro f hf
    simp only [readGroup, ↓reduceIte, rawGetGroup, List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · exact hStr f (by simpa [stringReadDeps] using h1)
    · exact hBig f h2
    · exact hNum f h3
  · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
    intro f hf
    simp only [readGroup, hNe, ↓reduceIte, rawIsValidGroup, List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · exact hStr f (by simpa [stringReadDeps, hNe] using h1)
    · exact hBig f h2
    · exact hNum f (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl <;> simp [numReadHelpers])

private theorem readGroup_group_of {d : Name} (hRead : IsPosRawReadDecl d) : Group (readGroup d) := by
  rcases hRead with rfl | rfl
  · simpa [readGroup] using rawGetGroup_group
  · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
    simpa [readGroup, hNe] using rawIsValidGroup_group

private theorem readReal_runInvariant (source : FwModule) : RunInvariant (ReadReal source) where
  cache {ss m out} h ok := by
    obtain ⟨hOrd, hNum, hBig, hStr⟩ := h
    have hOrd' := stringOrder_invariant.step rfl hOrd ok
    have hNum' := numReadReady_runInvariant.cache hNum ok
    have hBig' := bigPosReadReady_runInvariant.cache hBig ok
    refine ⟨hOrd', hNum', hBig', fun d hd hSrc => ?_⟩
    rcases hStr d hd hSrc with ⟨hMem, hImp⟩ | hHas
    · exact .inl ⟨(List.mem_cons.mp hMem).resolve_left (by intro hEq; cases hEq),
        (step_imports_posRaw (.inl hd) rfl (by intro hEq; cases hEq) ok).2 (by intro hEq; cases hEq) hImp⟩
    · have hTr := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
      exact .inr (has_of_stay hHas (fun f hf => (readGroup_group_of hd f hf).1) hTr.stay)
  tails {s ss m} n tail h := by
    obtain ⟨hOrd, hNum, hBig, hStr⟩ := h
    refine ⟨⟨hOrd.ord.2.2.2⟩, numReadReady_runInvariant.tails n tail hNum,
      bigPosReadReady_runInvariant.tails n tail hBig, fun d hd hSrc => ?_⟩
    rcases hStr d hd hSrc with ⟨hMem, hImp⟩ | hHas
    · rcases List.mem_cons.mp hMem with rfl | hMem'
      · simp [isTailCallStep] at tail
      · exact .inl ⟨hMem', hImp⟩
    · refine .inr fun f mem => ?_
      obtain ⟨g, hGMem, hSame⟩ := hHas f mem
      have hGSet := hSame.settled (readGroup_group_of hd f mem).1
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls; dsimp only
      by_cases hIdx : i < n
      · exact ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hSame⟩
      · exact ⟨(TailCall.rewriteFunction g).1,
          Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
          hSame.trans (tail_same g hGSet)⟩
  plan {xs ss m out} plain h ok := by
    obtain ⟨hOrd, hNum, hBig, hStr⟩ := h
    have hOrd' : StringOrder ss := ⟨hOrd.ord.suffix⟩
    have hNum' := numReadReady_runInvariant.plan plain hNum ok
    have hBig' := bigPosReadReady_runInvariant.plan plain hBig ok
    refine ⟨hOrd', hNum', hBig', fun d hd hSrc => ?_⟩
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at hStr
      exact hStr d hd hSrc
    · rcases hStr d hd hSrc with ⟨hMem, hImp⟩ | hHas
      · have hNoStr : ∀ s ∈ xs.toList, s ≠ .stringOperations := fun s hs =>
          hOrd.ord.noStr s (List.mem_append_left _ hs)
        rcases List.mem_append.mp hMem with hInXs | hInSs
        · have hStrP := steps_stringRead_has hd
            (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hNoStr hInXs
            (by show HasExtImport m d; exact hImp) r.steps
          have hStrOut : Has out.functions (stringReadDeps d) :=
            plan_new r hStrP fun f hf => by
              have hSub : f ∈ stringPosRawReadGroup := by
                rcases hd with rfl | rfl
                · exact rawGetGroup_sub f (stringReadDeps_sub_readGroup (.inl rfl) f hf)
                · exact rawIsValidGroup_sub f (stringReadDeps_sub_readGroup (.inr rfl) f hf)
              exact ⟨stringPosRawReadGroup_nonempty f hSub, stringPosRawReadGroup_isHelper f hSub⟩
          -- Since `.stringOperationsAvailable ∈ xs.toList`, `StringOrder` implies neither
          -- `.numericAvailable` nor `.bigNumeric` is in `ss`, so `hNum'` and `hBig'` give
          -- `Has out.functions numReadHelpers` and `Has out.functions bigPosReadHelpers`!
          have hNotAhead : .numericAvailable ∉ ss ∧ .bigNumeric ∉ ss := by
            have aux : ∀ {ys : List ResidentLinker.Step}, StringStepsOrdered (ys ++ ss) →
                .stringOperationsAvailable ∈ ys → .numericAvailable ∉ ss ∧ .bigNumeric ∉ ss := by
              intro ys
              induction ys with
              | nil => intro _ hm; cases hm
              | cons y ys ih =>
                intro ho hm
                rcases List.mem_cons.mp hm with rfl | hm'
                · have ⟨h1, h2⟩ := ho.2.2.1 rfl
                  exact ⟨fun h => h1 (List.mem_append_right _ h),
                         fun h => h2 (List.mem_append_right _ h)⟩
                · exact ih ho.2.2.2 hm'
            exact aux hOrd.ord hInXs
          have hNumOut : Has out.functions numReadHelpers := hNum'.resolve_left hNotAhead.1
          have hBigOut : Has out.functions bigPosReadHelpers := hBig'.resolve_left hNotAhead.2
          exact .inr (readGroup_of_parts hd hNumOut hBigOut hStrOut)
        · -- `.stringOperationsAvailable` is in `ss`, not in `xs` (by ordering or if not in `xs`
          -- then `HasExtImport` survives all of `xs`). Wait: check `¬ (.stringOperationsAvailable ∈ xs.toList)`
          -- — if it IS in `xs.toList`, we already handled it! Let's split on `∈ xs.toList` first.
          -- Actually we are already in the `.inr` branch of `List.mem_append.mp hMem`, so split:
          by_cases hAlso : .stringOperationsAvailable ∈ xs.toList
          · have hStrP := steps_stringRead_has hd
              (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hNoStr hAlso
              (by show HasExtImport m d; exact hImp) r.steps
            have hStrOut : Has out.functions (stringReadDeps d) :=
              plan_new r hStrP fun f hf => by
                have hSub : f ∈ stringPosRawReadGroup := by
                  rcases hd with rfl | rfl
                  · exact rawGetGroup_sub f (stringReadDeps_sub_readGroup (.inl rfl) f hf)
                  · exact rawIsValidGroup_sub f (stringReadDeps_sub_readGroup (.inr rfl) f hf)
                exact ⟨stringPosRawReadGroup_nonempty f hSub, stringPosRawReadGroup_isHelper f hSub⟩
            have hNotAhead : .numericAvailable ∉ ss ∧ .bigNumeric ∉ ss := by
              have aux : ∀ {ys : List ResidentLinker.Step}, StringStepsOrdered (ys ++ ss) →
                  .stringOperationsAvailable ∈ ys → .numericAvailable ∉ ss ∧ .bigNumeric ∉ ss := by
                intro ys
                induction ys with
                | nil => intro _ hm; cases hm
                | cons y ys ih =>
                  intro ho hm
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · have ⟨h1, h2⟩ := ho.2.2.1 rfl
                    exact ⟨fun h => h1 (List.mem_append_right _ h),
                           fun h => h2 (List.mem_append_right _ h)⟩
                  · exact ih ho.2.2.2 hm'
              exact aux hOrd.ord hAlso
            exact .inr (readGroup_of_parts hd (hNum'.resolve_left hNotAhead.1)
              (hBig'.resolve_left hNotAhead.2) hStrOut)
          · have hImpFwd : ∀ {ys : List ResidentLinker.Step} {a b : FwModule},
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
                have hMid := (step_imports_posRaw (.inl hd) (pl t (by simp)) (ns t (by simp)) h1).2 hTne ha
                exact ih (fun u hu => pl u (List.mem_cons_of_mem _ hu))
                  (fun u hu => ns u (List.mem_cons_of_mem _ hu))
                  (fun hm => nsa (List.mem_cons_of_mem _ hm)) hMid h2
            rcases applyPersistentPlan_extImport_iff (n := d) ok with rfl | ⟨p', hSteps', hIff'⟩
            · exact .inl ⟨hInSs, hImp⟩
            · have hImpP := hImpFwd (fun s ms => plain s (Array.mem_toList_iff.mp ms))
                hNoStr hAlso (by show HasExtImport m d; exact hImp) hSteps'
              exact .inl ⟨hInSs, hIff'.mpr hImpP⟩
      · exact .inr (plan_function r hHas (readGroup_group_of hd))

/-! ### Start preservation (`installFunctions` + `Linker.Front`) -/

open private installPanic validateOutput from Fir.Wasm.Emit.ResidentPanicReport in
private theorem hasExtImport_of_installFunctions {config : ResidentPanicReport.Config}
    {m p : FwModule} {d : ResidentPanicReport.Descriptor} {n : Name}
    (hNePanic : n ≠ ResidentPanicReport.panicFunction.name)
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    HasExtImport p n ↔ HasExtImport m n := by
  have hPanic : ∀ m0 m1, installPanic m0 = .ok m1 → (HasExtImport m1 n ↔ HasExtImport m0 n) := by
    intro m0 m1 hP
    unfold installPanic at hP
    cases hF : m0.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) with
    | none => simp only [hF, Pure.pure, Except.pure] at hP; cases hP; exact Iff.rfl
    | some imp =>
      simp only [hF] at hP
      by_cases hSig : (imp.signature == {
          params := ResidentPanicReport.panicFunction.params.map (·.2),
          results := ResidentPanicReport.panicFunction.results }) = true
      · simp only [hSig, ↓reduceIte, Pure.pure, Except.pure] at hP; cases hP
        constructor
        · intro h1
          obtain ⟨im, hMem, hDecl⟩ := Array.any_eq_true'.mp h1
          rcases Array.mem_append.mp hMem with hRt | hFlt
          · obtain ⟨_, _, hEq⟩ := Array.mem_iff_getElem.mp hRt
            simp [Fir.Wasm.runtimeImport] at hEq
            rw [← hEq] at hDecl; simp [Fir.Wasm.Import.declaration?] at hDecl
          · exact Array.any_eq_true'.mpr ⟨im, (Array.mem_filter.mp hFlt).1, hDecl⟩
        · intro h0
          obtain ⟨im, hMem, hDecl⟩ := Array.any_eq_true'.mp h0
          have hDeclEq : im.declaration? = some n := beq_iff_eq.mp hDecl
          have hOpNone : im.operation?.isNone = true := by
            cases hK : im.key with
            | runtime _ => simp [Fir.Wasm.Import.declaration?, hK] at hDeclEq
            | external _ => simp [Fir.Wasm.Import.operation?, hK]
          exact Array.any_eq_true'.mpr ⟨im,
            Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, by simp [hOpNone, hDeclEq, hNePanic]⟩),
            hDecl⟩
      · simp [hSig, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hP
  have hValOut : ∀ m0 m1, validateOutput m0 = .ok m1 → m1 = m0 := by
    intro m0 m1 hV
    unfold validateOutput at hV
    cases hW : Fir.Wasm.validateModule m0 with
    | error _ => simp [hW, Except.mapError, Except.map] at hV
    | ok _ => simp [hW, Except.mapError, Except.map] at hV; exact hV.symm
  have hP : Post (fun res : FwModule × ResidentPanicReport.Descriptor =>
      HasExtImport res.1 n ↔ HasExtImport m n)
      (ResidentPanicReport.installFunctions config m) := by
    unfold ResidentPanicReport.installFunctions; post
    rename_i m1 hIns _ hVal
    rw [hValOut _ _ hVal]
    exact hPanic m m1 hIns
  exact hP (p, d) ok

open private routeOne from Fir.Wasm.Emit.CachedExport in
private theorem hasExtImport_of_front {policy : ResidentLinker.Policy}
    {p s : FwModule} {n : Name} (front : Linker.Front policy p s) :
    HasExtImport s n ↔ HasExtImport p n := by
  obtain ⟨routed, hRoute, hTails, _⟩ := front
  have hImpR : routed.imports = p.imports := by
    cases hPub : policy.publicExports with
    | none => rw [hPub] at hRoute; exact congrArg Fir.Wasm.Module.imports hRoute
    | some exports =>
      rw [hPub] at hRoute; dsimp only at hRoute
      have hOne : ∀ m0 nm, Post (fun m1 : FwModule => m1.imports = m0.imports) (routeOne m0 nm) := by
        intro m0 nm; unfold routeOne; post
      have hFold : ∀ (xs : List Name) (m0 m1 : FwModule),
          xs.foldlM routeOne m0 = .ok m1 → m1.imports = m0.imports := by
        intro xs
        induction xs with
        | nil => intro m0 m1 hF; cases hF; rfl
        | cons x xs ih =>
          intro m0 m1 hF
          rw [List.foldlM_cons] at hF
          obtain ⟨mid, hM, hR⟩ := Linker.bind_ok hF
          exact (ih mid m1 hR).trans (hOne m0 x mid hM)
      unfold CachedExport.route at hRoute
      rw [← Array.foldlM_toList] at hRoute
      exact hFold exports.toList p routed hRoute
  have hImpMid : HasExtImport (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed) n ↔ HasExtImport p n := by
    have hTyped : (Linker.typed policy routed).imports = routed.imports := rfl
    split
    · have hEq : (ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)).imports =
          (Fir.Wasm.collectRuntimeOps
            (ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)).functions).mapIdx
            Fir.Wasm.runtimeImport ++ (Linker.typed policy routed).imports.filter (·.operation?.isNone) := by
        unfold ResidentRelease.specializeCheckedDecrements; rfl
      unfold HasExtImport; rw [hEq]
      constructor
      · intro h1; have h2 := hasExtImport_of_runtime_filter_back h1
        simpa [HasExtImport, hTyped, hImpR] using h2
      · intro h0; exact hasExtImport_of_runtime_filter (by simpa [HasExtImport, hTyped, hImpR] using h0)
    · simp only [HasExtImport, hTyped, hImpR]
  have hTailsImp : s.imports = (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed).imports := by
    generalize (if policy.steps.contains ResidentLinker.Step.releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed) = mMid at hTails ⊢
    unfold sourceTailCalls at hTails
    split at hTails
    · obtain ⟨res, hE, hTails⟩ := Linker.bind_ok hTails
      have hE' := CompiledAbi.mapError_ok hE
      unfold TailCall.eliminateDirectSelfCalls at hE'
      simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at hE'
      cases hE'
      split at hTails
      · simp [throw, throwThe, MonadExceptOf.throw] at hTails
      · simp only [Pure.pure, Except.pure] at hTails; cases hTails; rfl
    · simp only [Pure.pure, Except.pure] at hTails; cases hTails; rfl
  simpa [HasExtImport, hTailsImp] using hImpMid

private theorem policy_mem_steps (art : BinaryArtifact) (entries : Array Name) :
    .numericAvailable ∈ (Linker.artifactFrontPolicy art entries).steps.toList ∧
    .bigNumeric ∈ (Linker.artifactFrontPolicy art entries).steps.toList ∧
    .stringOperationsAvailable ∈ (Linker.artifactFrontPolicy art entries).steps.toList := by
  simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.closedApplicationFamilySteps]

/-! ### `Rooted` for all 5 `String.Pos.Raw.*` helpers after `.stringOperationsAvailable` -/

mutual
private theorem noSelfTail_of_callsNe {f : FwFunction} :
    ∀ p : List Ins, Calls (fun n => n ≠ f.name) p →
      containsDirectSelfTailCall f p = false
  | p, h => by
    rw [containsDirectSelfTailCall.eq_def]
    split
    · next callee => rw [Calls, CallsOne] at h; exact beq_false_of_ne h.1
    · next callee _ _ => rw [Calls, CallsOne] at h; simp [beq_false_of_ne h.1]
    · next i rest _ _ =>
      rw [Calls] at h
      rw [noSelfTailOne_of_callsNe i h.1, noSelfTail_of_callsNe rest h.2]; rfl
    · rfl
termination_by p => sizeOf p

private theorem noSelfTailOne_of_callsNe {f : FwFunction} :
    ∀ i : Ins, CallsOne (fun n => n ≠ f.name) i →
      instructionContainsDirectSelfTailCall f i = false
  | i, h => by
    cases i
    case block l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case loop l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case ifElse a b =>
      rw [CallsOne] at h
      simp only [instructionContainsDirectSelfTailCall]
      rw [noSelfTail_of_callsNe a h.1, noSelfTail_of_callsNe b h.2]; rfl
    all_goals simp only [instructionContainsDirectSelfTailCall]
termination_by i => sizeOf i
end

/-- Helper function for each of the 5 `String.Pos.Raw.*` declarations. -/
def posRawHelper (d : Name) : FwFunction :=
  if d = ``String.Pos.Raw.get then ResidentString.rawGetFunction
  else if d = ``String.Pos.Raw.isValid then ResidentString.rawIsValidFunction
  else if d = ``String.Pos.Raw.next then ResidentString.rawNextFunction
  else if d = ``String.Pos.Raw.prev then ResidentString.rawPrevFunction
  else ResidentString.rawExtractFunction

theorem posRawHelper_name {d : Name} (h : IsPosRawDecl d) :
    (posRawHelper d).name = ResidentString.externalName d := by
  rcases h with (rfl | rfl) | (rfl | rfl | rfl) <;>
    simp [posRawHelper, ResidentString.rawGetFunction, ResidentString.rawIsValidFunction,
      ResidentString.rawNextFunction, ResidentString.rawPrevFunction,
      ResidentString.rawExtractFunction, extractAliasFunction]

private theorem posRawHelper_rooted {d : Name} (hPos : IsPosRawDecl d) {m out : FwModule}
    (hBig : HasNames m.functions bigPosAllHelpers)
    (hImp : HasExtImport m d)
    (ok : applyStep false .stringOperationsAvailable m = .ok out) :
    Rooted out.functions (posRawHelper d) := by
  obtain ⟨_, hInt, hExt, hDec, hNxt, hExtr, hNum⟩ :=
    (string_internalizeAvailable_uncond hPos ok).1 hImp
  have hTr := step_track (W := fun _ => False) (by rfl)
    (fun _ h => h.elim) m out ok
  have hBigOut : HasNames out.functions bigPosAllHelpers := hasNames_of_names hBig hTr.names
  have hHasBig : ∀ f ∈ bigPosAllHelpers, ∃ g ∈ out.functions, g.name = f.name := hBigOut
  have hHasInt : ∀ f ∈ ResidentString.internalFunctions, ∃ g ∈ out.functions, g.name = f.name :=
    fun f hf => ⟨f, hInt f hf, rfl⟩
  have hBigNatAdd : ResidentBigNumeric.externalName `Nat.add = ResidentBigNumeric.natAddFunction.name := rfl
  have hBigNatSub : ResidentBigNumeric.externalName `Nat.sub = ResidentBigNumeric.natSubFunction.name := rfl
  rcases hPos with (rfl | rfl) | (rfl | rfl | rfl)
  · -- `String.Pos.Raw.get`
    have hHere : ∃ g ∈ out.functions, Same ResidentString.rawGetFunction g :=
      ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
    have hCalls : Calls (fun n => ∃ g ∈ out.functions, g.name = n) ResidentString.rawGetFunction.body := by
      refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
      have hD : declCalls ResidentString.rawGetFunction.body = [
          ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
          ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
          ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
          ResidentString.isBoundaryName, ResidentString.decodeCharFunction.name] := rfl
      rw [hD] at hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hHasInt ResidentString.validateFunction (by simp [ResidentString.internalFunctions])
      · exact hHasBig ResidentBigNumeric.validateNaturalFunction (by simp [bigPosAllHelpers, bigPosReadHelpers])
      · exact hHasBig ResidentBigNumeric.naturalCountFunction (by simp [bigPosAllHelpers, bigPosReadHelpers])
      · exact hNum _ (by simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
      · exact hNum _ (by simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
      · exact hHasInt ResidentString.byteLengthFunction (by simp [ResidentString.internalFunctions])
      · exact hHasInt ResidentString.isBoundaryFunction (by simp [ResidentString.internalFunctions])
      · exact ⟨_, hDec rfl, rfl⟩
    exact {
      here := hHere
      settled := (stringPosRawReadGroup_group ResidentString.rawGetFunction (by simp [stringPosRawReadGroup])).1
      calls := hCalls
      helper := stringPosRawReadGroup_isHelper ResidentString.rawGetFunction (by simp [stringPosRawReadGroup])
      real := stringPosRawReadGroup_nonempty ResidentString.rawGetFunction (by simp [stringPosRawReadGroup]) }
  · -- `String.Pos.Raw.isValid`
    have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
    simp only [posRawHelper, hNe, ↓reduceIte]
    have hHere : ∃ g ∈ out.functions, Same ResidentString.rawIsValidFunction g :=
      ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
    have hCalls : Calls (fun n => ∃ g ∈ out.functions, g.name = n) ResidentString.rawIsValidFunction.body := by
      refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
      have hD : declCalls ResidentString.rawIsValidFunction.body = [
          ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
          ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
          ResidentNumeric.naturalHighName, ResidentString.byteLengthName,
          ResidentString.isBoundaryName] := rfl
      rw [hD] at hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hHasInt ResidentString.validateFunction (by simp [ResidentString.internalFunctions])
      · exact hHasBig ResidentBigNumeric.validateNaturalFunction (by simp [bigPosAllHelpers, bigPosReadHelpers])
      · exact hHasBig ResidentBigNumeric.naturalCountFunction (by simp [bigPosAllHelpers, bigPosReadHelpers])
      · exact hNum _ (by simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
      · exact hNum _ (by simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
      · exact hHasInt ResidentString.byteLengthFunction (by simp [ResidentString.internalFunctions])
      · exact hHasInt ResidentString.isBoundaryFunction (by simp [ResidentString.internalFunctions])
    exact {
      here := hHere
      settled := (stringPosRawReadGroup_group ResidentString.rawIsValidFunction (by simp [stringPosRawReadGroup])).1
      calls := hCalls
      helper := stringPosRawReadGroup_isHelper ResidentString.rawIsValidFunction (by simp [stringPosRawReadGroup])
      real := stringPosRawReadGroup_nonempty ResidentString.rawIsValidFunction (by simp [stringPosRawReadGroup]) }
  · -- `String.Pos.Raw.next`
    have h1 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.isValid := by decide
    simp only [posRawHelper, h1, h2, ↓reduceIte]
    have hHere : ∃ g ∈ out.functions, Same ResidentString.rawNextFunction g :=
      ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
    have hCallsH : Calls (fun n => n = ResidentString.nextFunction.name) ResidentString.rawNextFunction.body := by
      simp [ResidentString.rawNextFunction, ResidentString.nextFunction, Calls, CallsOne]
    have hSet : Settled ResidentString.rawNextFunction := {
      name := free_allSixHelpers.2.2.1.1
      calls := hCallsH.imp (fun _ eq => by rw [eq]; exact isHelper_allSixHelpers.2.2.2.1) _
      tail := noSelfTail_of_callsNe _ (hCallsH.imp (fun _ eq => by
        rw [eq]
        simp [ResidentString.nextFunction, ResidentString.rawNextFunction,
          stringExtName_internalNext, stringExtName_rawNext]) _) }
    exact {
      here := hHere
      settled := hSet
      calls := hCallsH.imp (fun _ eq => ⟨_, hNxt rfl, eq.symm⟩) _
      helper := isHelper_allSixHelpers.2.2.1
      real := by decide }
  · -- `String.Pos.Raw.prev`
    have h1 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.next := by decide
    simp only [posRawHelper, h1, h2, h3, ↓reduceIte]
    have hHere : ∃ g ∈ out.functions, Same ResidentString.rawPrevFunction g :=
      ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
    have hD : declCalls ResidentString.rawPrevFunction.body = [
        ResidentString.validateName, ResidentBigNumeric.validateNaturalName,
        ResidentBigNumeric.naturalCountName, ResidentNumeric.naturalLowName,
        ResidentNumeric.naturalHighName, ResidentBigNumeric.natSubFunction.name,
        ResidentString.byteLengthName, ResidentString.makeNatural32Name,
        ResidentString.isBoundaryName, ResidentString.makeNatural32Name] := rfl
    have hMakeNat32Helper : isHelper ResidentString.makeNatural32Name = true :=
      isHelper_of_simple "fir_string_make_natural32" (by decide) (by decide)
    have hBigSubHelper : isHelper ResidentBigNumeric.natSubFunction.name = true :=
      (bigPosAllHelpers_real ResidentBigNumeric.natSubFunction (by simp [bigPosAllHelpers])).2
    have hCallsHelper : Calls (fun n => isHelper n = true) ResidentString.rawPrevFunction.body := by
      refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
      rw [hD] at hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact stringPosRawReadGroup_isHelper ResidentString.validateFunction (by simp [stringPosRawReadGroup])
      · exact stringPosRawReadGroup_isHelper ResidentBigNumeric.validateNaturalFunction (by simp [stringPosRawReadGroup])
      · exact stringPosRawReadGroup_isHelper ResidentBigNumeric.naturalCountFunction (by simp [stringPosRawReadGroup])
      · exact stringPosRawReadGroup_isHelper ResidentNumeric.naturalLowFunction (by simp [stringPosRawReadGroup])
      · exact stringPosRawReadGroup_isHelper ResidentNumeric.naturalHighFunction (by simp [stringPosRawReadGroup])
      · exact hBigSubHelper
      · exact stringPosRawReadGroup_isHelper ResidentString.byteLengthFunction (by simp [stringPosRawReadGroup])
      · exact hMakeNat32Helper
      · exact stringPosRawReadGroup_isHelper ResidentString.isBoundaryFunction (by simp [stringPosRawReadGroup])
      · exact hMakeNat32Helper
    have hCallsNe : Calls (fun n => n ≠ ResidentString.rawPrevFunction.name) ResidentString.rawPrevFunction.body := by
      refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
      rw [hD] at hn
      have hPrevN : ResidentString.rawPrevFunction.name = `fir_ext_String_Pos_Raw_prev :=
        stringExtName_rawPrev
      have hSubN : ResidentBigNumeric.natSubFunction.name = `fir_big_ext_Nat_sub :=
        residentBigNumeric_extName_eq "Nat" "sub" "Nat_sub"
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hPrevN]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hSubN] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hCallsOut : Calls (fun n => ∃ g ∈ out.functions, g.name = n) ResidentString.rawPrevFunction.body := by
      refine calls_of_declCalls _ (by decide +kernel) fun n hn => ?_
      rw [hD] at hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hHasInt ResidentString.validateFunction (by simp [ResidentString.internalFunctions])
      · exact hHasBig ResidentBigNumeric.validateNaturalFunction (by simp [bigPosAllHelpers, bigPosReadHelpers])
      · exact hHasBig ResidentBigNumeric.naturalCountFunction (by simp [bigPosAllHelpers, bigPosReadHelpers])
      · exact hNum _ (by simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
      · exact hNum _ (by simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
      · exact hHasBig ResidentBigNumeric.natSubFunction (by simp [bigPosAllHelpers])
      · exact hHasInt ResidentString.byteLengthFunction (by simp [ResidentString.internalFunctions])
      · exact hHasInt ResidentString.makeNatural32Function (by simp [ResidentString.internalFunctions])
      · exact hHasInt ResidentString.isBoundaryFunction (by simp [ResidentString.internalFunctions])
      · exact hHasInt ResidentString.makeNatural32Function (by simp [ResidentString.internalFunctions])
    exact {
      here := hHere
      settled := ⟨free_allSixHelpers.2.2.2.2.1.1, hCallsHelper, noSelfTail_of_callsNe _ hCallsNe⟩
      calls := hCallsOut
      helper := isHelper_allSixHelpers.2.2.2.2.1
      real := by decide }
  · -- `String.Pos.Raw.extract`
    have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
    have h4 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
    simp only [posRawHelper, h1, h2, h3, h4, ↓reduceIte]
    have hHere : ∃ g ∈ out.functions, Same ResidentString.rawExtractFunction g :=
      ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) rfl, .refl _⟩
    have hCallsH : Calls (fun n => n = ResidentString.extractFunction.name) ResidentString.rawExtractFunction.body := by
      simp [ResidentString.rawExtractFunction, extractAliasFunction, ResidentString.extractFunction, Calls, CallsOne]
    have hSet : Settled ResidentString.rawExtractFunction := {
      name := free_allSixHelpers.2.2.2.2.2.1.1
      calls := hCallsH.imp (fun _ eq => by rw [eq]; exact isHelper_allSixHelpers.2.2.2.2.2.2.1) _
      tail := noSelfTail_of_callsNe _ (hCallsH.imp (fun _ eq => by
        rw [eq]
        have hE : ResidentString.extractFunction.name = `fir_ext_String_Internal_extract :=
          stringExtName_internalExtract
        have hR : ResidentString.rawExtractFunction.name = `fir_ext_String_Pos_Raw_extract :=
          stringExtName_rawExtract
        rw [hE, hR]; decide) _) }
    exact {
      here := hHere
      settled := hSet
      calls := hCallsH.imp (fun _ eq => ⟨_, hExtr rfl, eq.symm⟩) _
      helper := isHelper_allSixHelpers.2.2.2.2.2.1
      real := by decide }

/-! ### Complete `HelperInstalled` for the read family AND the allocating family -/

/-- `Make` relation for the two non-allocating `String.Pos.Raw` read primitives (`get`, `isValid`).
Ships the exact minimal closed helper group (`rawGetGroup` / `rawIsValidGroup`). -/
def readMake : Make := fun source t p fs =>
  ∃ d, t = .declaration d ∧ IsPosRawReadDecl d ∧ HasExtImport source d ∧
    p = [.call (.declaration (posRawHelper d).name)] ∧ fs = readGroup d

theorem readGroup_head {d : Name} (h : IsPosRawReadDecl d) :
    (readGroup d).head? = some (posRawHelper d) := by
  rcases h with rfl | rfl
  · rfl
  · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
    simp [readGroup, posRawHelper, hNe, rawIsValidGroup, rawIsValidStringDeps]

/-- Complete `HelperInstalled` for `{String.Pos.Raw.get, String.Pos.Raw.isValid}`. -/
def readInstalled :
    HelperInstalled (fun t => ∃ d, t = .declaration d ∧ IsPosRawReadDecl d) readMake :=
  HelperInstalled.of_steps NamesInv ReadReal namesInv_invariant readReal_runInvariant
    (start := by
      intro program entries art p s d _ install front
      have hOrd := policy_stringOrder art entries
      have ⟨hNumM, hBigM, hStrM⟩ := policy_mem_steps art entries
      have hImpEq : ∀ n, IsPosRawDecl n → (HasExtImport s n ↔ HasExtImport (prepare art.source) n) := fun n hn =>
        (hasExtImport_of_front front).trans (hasExtImport_of_installFunctions
          (fun hEq => hn.not_flat ⟨"panicCore", hEq⟩) install)
      exact ⟨⟨⟨hOrd, fun nm hnm h => (hImpEq nm hnm).mp h⟩, .inl hBigM⟩,
        ⟨hOrd, .inl hNumM, .inl hBigM, fun nm hnm h => .inl ⟨hStrM, (hImpEq nm (.inl hnm)).mpr h⟩⟩⟩)
    (step := by
      rintro source _ ⟨d, rfl, hRead⟩ s nc light ss m out ⟨⟨hOrd, hImpSub⟩, hBig⟩ run
      by_cases hs : s = .stringOperationsAvailable
      · subst hs
        have hNotBig : .bigNumeric ∉ ss := (hOrd.ord.2.2.1 rfl).2
        have hBigHas : HasNames m.functions bigPosAllHelpers :=
          hBig.resolve_left (fun hm => by
            rcases List.mem_cons.mp hm with hEq | hm'
            · cases hEq
            · exact hNotBig hm')
        by_cases hImp : HasExtImport m d
        · have hSl := (string_internalizeAvailable_uncond (.inl hRead) run).1 hImp |>.1
          have hRoot := posRawHelper_rooted (.inl hRead) hBigHas hImp run
          have hHead := readGroup_head hRead
          refine ⟨[.call (.declaration (posRawHelper d).name)],
            .inr ⟨readGroup d, ⟨d, rfl, hRead, hImpSub d (.inl hRead) hImp, rfl, rfl⟩,
              fun f hf => by rw [hHead] at hf; cases Option.some.inj hf; exact hRoot,
              by simp [Calls, CallsOne, hHead]⟩,
            fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          rw [posRawHelper_name (.inl hRead)]
          exact ⟨g, there, (slot cells).2⟩
        · have hSl := (string_internalizeAvailable_uncond (.inl hRead) run).2 hImp
          refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSl i f at_
          exact ⟨g, there, (slot cells).2⟩
      · have hSl := step_keeps_nonString (.inl hRead) nc light hOrd.ord.1 hs m out run
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hSl i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (finish := by
      rintro source _ p fs x _ ⟨d, rfl, hRead, hSrc, rfl, rfl⟩ ⟨_, _, _, hStr⟩ _
      rcases hStr d hRead hSrc with ⟨hMem, _⟩ | hHas
      · cases hMem
      · exact hHas)

/-- `Make` relation for the three allocating `String.Pos.Raw` primitives (`next`, `prev`, `extract`). -/
def allocMake : Make := fun _ t p fs =>
  ∃ d, t = .declaration d ∧ IsPosRawAllocDecl d ∧
    p = [.call (.declaration (posRawHelper d).name)] ∧ fs = [posRawHelper d]

/-- Complete `HelperInstalled` for `{String.Pos.Raw.next, String.Pos.Raw.prev, String.Pos.Raw.extract}`,
ready to snap directly into `HelperEntry` once allocating `Served` lands. -/
def allocInstalled :
    HelperInstalled (fun t => ∃ d, t = .declaration d ∧ IsPosRawAllocDecl d) allocMake :=
  HelperInstalled.of_steps NamesInv (fun _ _ _ => True) namesInv_invariant (fun _ => .any)
    (start := by
      intro program entries art p s d _ install front
      have hOrd := policy_stringOrder art entries
      have ⟨_, hBigM, _⟩ := policy_mem_steps art entries
      have hImpEq : ∀ n, IsPosRawDecl n → (HasExtImport s n ↔ HasExtImport (prepare art.source) n) := fun n hn =>
        (hasExtImport_of_front front).trans (hasExtImport_of_installFunctions
          (fun hEq => hn.not_flat ⟨"panicCore", hEq⟩) install)
      exact ⟨⟨⟨hOrd, fun nm hnm h => (hImpEq nm hnm).mp h⟩, .inl hBigM⟩, trivial⟩)
    (step := by
      rintro source _ ⟨d, rfl, hAlloc⟩ s nc light ss m out ⟨⟨hOrd, _⟩, hBig⟩ run
      by_cases hs : s = .stringOperationsAvailable
      · subst hs
        have hNotBig : .bigNumeric ∉ ss := (hOrd.ord.2.2.1 rfl).2
        have hBigHas : HasNames m.functions bigPosAllHelpers :=
          hBig.resolve_left (fun hm => by
            rcases List.mem_cons.mp hm with hEq | hm'
            · cases hEq
            · exact hNotBig hm')
        by_cases hImp : HasExtImport m d
        · have hSl := (string_internalizeAvailable_uncond (.inr hAlloc) run).1 hImp |>.1
          have hRoot := posRawHelper_rooted (.inr hAlloc) hBigHas hImp run
          refine ⟨[.call (.declaration (posRawHelper d).name)],
            .inr ⟨[posRawHelper d], ⟨d, rfl, hAlloc, rfl, rfl⟩,
              by simpa using hRoot, by simp [Calls, CallsOne]⟩,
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
      rintro _ _ _ _ x _ ⟨d, rfl, _, rfl, rfl⟩ _ there
      exact there (posRawHelper d) rfl)

/-- Metadata lemmas for the allocating `String.Pos.Raw.{next, prev, extract}` family. -/
def allocScratch : CallTarget → List FVarId := fun _ => []

theorem allocReserved {t : CallTarget} {v : FVarId} (mem : v ∈ allocScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) :=
  (List.not_mem_nil mem).elim

theorem allocNames {m : Spec.Module} {n : Name} (h : AllocTyped m n) :
    ¬ Binary.ExternalNames.Flat n :=
  h.1.not_flat

theorem allocOrdinary {m : Spec.Module} {n : Name} {d : Spec.Decl} {attr : ExternAttrData}
    (h : AllocTyped m n) (found : m.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    Spec.isPanicCore n attr = false :=
  (h.2 d found attr ext).1

theorem allocFree {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : allocMake source t p fs) : ∀ f ∈ fs, Linker.Free f.name := by
  obtain ⟨d, rfl, hAlloc, rfl, rfl⟩ := made
  intro f hf
  cases List.mem_singleton.mp hf
  rcases hAlloc with rfl | rfl | rfl
  · have h1 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.next : Name) ≠ ``String.Pos.Raw.isValid := by decide
    simpa [posRawHelper, h1, h2] using free_allSixHelpers.2.2.1
  · have h1 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.prev : Name) ≠ ``String.Pos.Raw.next := by decide
    simpa [posRawHelper, h1, h2, h3] using free_allSixHelpers.2.2.2.2.1
  · have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
    have h4 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
    simpa [posRawHelper, h1, h2, h3, h4] using free_allSixHelpers.2.2.2.2.2.1

theorem allocFalls {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : allocMake source t p fs) : Linker.Falls p ∧ p ≠ [] := by
  obtain ⟨_, _, _, rfl, _⟩ := made
  simp [Linker.Falls, Linker.flows, Linker.flowsOne]

end LinkerSide

/-! ## Section 4: Operation proofs & complete unconditional `HelperEntry` -/

section EntrySide

open private decoded_helper_of_kept kept_has_member checkInstructions_validate checkInstructions_decodeChar
  decodePhysicalLanes_two_i32 unpack_string_and_canonical_pos posRawRead_no_exhausted_trap
  callSignature?_of_closed_same from FirTalos.Binary.StringPosRawContract

/-- Any `.declaration callee` appearing in a validated function of a closed module exists by
name in `linked.functions`. -/
private theorem callee_mem_of_valid {linked : FwModule} {f : FwFunction} {callee : Name}
    (valid : Fir.Wasm.validateModule linked = .ok ())
    (closed : linked.imports = #[])
    (mem : f ∈ linked.functions)
    (called : .declaration callee ∈ FirTalos.Renaming.callees f.body) :
    ∃ h ∈ linked.functions, h.name = callee := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule linked f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := Fir.Wasm.validateFunction_facts ok
  obtain ⟨_, sig⟩ := FirTalos.Renaming.checked_calls checked (.declaration callee) called
  have sig' := (FirTalos.Renaming.checkIndex_signature linked (.declaration callee)).symm.trans sig
  simp only [Fir.Wasm.Module.callSignature?, closed, Array.find?_empty] at sig'
  cases hF : linked.functions.find? (·.name == callee) with
  | none => simp [hF] at sig'
  | some h => exact ⟨h, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp (by simpa using Array.find?_some hF)⟩

/-- Extract `BigPosCallees` plus the minimal `rawIsValid` callees from `Kept linked.functions rawIsValidGroup`
whenever `rawIsValidFunction` is present in `linked.functions`. -/
private theorem decode_rawIsValid_min {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (hKept : Kept linked.functions rawIsValidGroup)
    (hHead : ∃ h ∈ linked.functions, h.name = ResidentString.rawIsValidFunction.name) :
    ∃ (_ : BigPosCallees linked (translated linked rows)),
      ∃ valStrIdx lenIdx bndIdx expIdx gValStr gLen gBnd gExp,
        FirTalos.callIndex? linked (.declaration ResidentString.validateName) = some valStrIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentString.byteLengthName) = some lenIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentString.isBoundaryName) = some bndIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
        FirTalos.function linked ResidentString.validateFunction = .ok gValStr ∧
        (translated linked rows).funcs[valStrIdx]? = some gValStr ∧
        FirTalos.function linked ResidentString.byteLengthFunction = .ok gLen ∧
        (translated linked rows).funcs[lenIdx]? = some gLen ∧
        FirTalos.function linked ResidentString.isBoundaryFunction = .ok gBnd ∧
        (translated linked rows).funcs[bndIdx]? = some gBnd ∧
        FirTalos.function linked ResidentString.expectedAllocationFunction = .ok gExp ∧
        (translated linked rows).funcs[expIdx]? = some gExp := by
  have step : ∀ {u : FwFunction} (v : FwFunction), u ∈ rawIsValidGroup → v ∈ rawIsValidGroup →
      (∃ k ∈ linked.functions, Same u k) →
      .declaration v.name ∈ FirTalos.Renaming.callees u.body →
      ∃ k ∈ linked.functions, Same v k := by
    intro u v _ hv ⟨k, hk, hSame⟩ hCal
    have hMemV := callee_mem_of_valid d.valid d.closed hk (hSame.body ▸ hCal)
    exact kept_has_member hKept hv hMemV
  have hHeadS := kept_has_member hKept (by simp [rawIsValidGroup, rawIsValidStringDeps]) hHead
  have hValS := step ResidentString.validateFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup, rawIsValidStringDeps]) hHeadS (by decide +kernel)
  have hLenS := step ResidentString.byteLengthFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup, rawIsValidStringDeps]) hHeadS (by decide +kernel)
  have hBndS := step ResidentString.isBoundaryFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup, rawIsValidStringDeps]) hHeadS (by decide +kernel)
  have hBVNS := step ResidentBigNumeric.validateNaturalFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup, bigPosReadHelpers]) hHeadS (by decide +kernel)
  have hBCS := step ResidentBigNumeric.naturalCountFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup, bigPosReadHelpers]) hHeadS (by decide +kernel)
  have hNLoS := step ResidentNumeric.naturalLowFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup]) hHeadS (by decide +kernel)
  have hNHiS := step ResidentNumeric.naturalHighFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup]) hHeadS (by decide +kernel)
  have hExpS := step ResidentString.expectedAllocationFunction (by simp [rawIsValidGroup, rawIsValidStringDeps])
    (by simp [rawIsValidGroup, rawIsValidStringDeps]) hValS (by decide +kernel)
  have hBVCS := step ResidentBigNumeric.validateCommonFunction (by simp [rawIsValidGroup, bigPosReadHelpers])
    (by simp [rawIsValidGroup, bigPosReadHelpers]) hBVNS (by decide +kernel)
  have hBLoS := step ResidentBigNumeric.naturalLowFunction (by simp [rawIsValidGroup, bigPosReadHelpers])
    (by simp [rawIsValidGroup, bigPosReadHelpers]) hBVNS (by decide +kernel)
  have hBHiS := step ResidentBigNumeric.naturalHighFunction (by simp [rawIsValidGroup, bigPosReadHelpers])
    (by simp [rawIsValidGroup, bigPosReadHelpers]) hBVNS (by decide +kernel)
  have hExpSig : Fir.Wasm.Module.callSignature? linked (.declaration ResidentString.expectedAllocationName) =
      some ResidentString.expectedAllocationFunction.signature := by
    obtain ⟨k, hk, hs⟩ := hExpS; exact callSignature?_of_closed_same d.valid d.closed hk hs
  obtain ⟨valStrIdx, gValStr, h1, h1a, h1f⟩ :=
    decoded_helper_of_kept (f := ResidentString.validateFunction) d hValS
      (.inr (.inr (checkInstructions_validate d.hasMemory hExpSig)))
  obtain ⟨lowIdx, gLow, h3, h3a, h3f⟩ :=
    decoded_helper_of_kept (f := ResidentNumeric.naturalLowFunction) d hNLoS (.inr (.inl rfl))
  obtain ⟨highIdx, gHigh, h4, h4a, h4f⟩ :=
    decoded_helper_of_kept (f := ResidentNumeric.naturalHighFunction) d hNHiS (.inr (.inl rfl))
  obtain ⟨lenIdx, gLen, h5, h5a, h5f⟩ :=
    decoded_helper_of_kept (f := ResidentString.byteLengthFunction) d hLenS (.inr (.inl rfl))
  obtain ⟨bndIdx, gBnd, h6, h6a, h6f⟩ :=
    decoded_helper_of_kept (f := ResidentString.isBoundaryFunction) d hBndS (.inr (.inl rfl))
  obtain ⟨expIdx, gExp, h8, h8a, h8f⟩ :=
    decoded_helper_of_kept (f := ResidentString.expectedAllocationFunction) d hExpS (.inl rfl)
  obtain ⟨bigCountIdx, gBigCount, hBC, hBCa, hBCf⟩ :=
    decoded_helper_of_kept (f := ResidentBigNumeric.naturalCountFunction) d hBCS (.inr (.inl rfl))
  obtain ⟨kBVC, hkBVC, hBVCSame⟩ := hBVCS
  obtain ⟨bvcIdx, gBVC, hBVCCall, _, hBVCAdapt, hBVCAt⟩ := decoded_func_of_mem d hkBVC
  rw [hBVCSame.name] at hBVCCall
  obtain ⟨kBVN, hkBVN, hBVNSame⟩ := hBVNS
  obtain ⟨bvnIdx, gBVN, hBVNCall, _, hBVNAdapt, hBVNAt⟩ := decoded_func_of_mem d hkBVN
  rw [hBVNSame.name] at hBVNCall
  obtain ⟨kBLo, hkBLo, hBLoSame⟩ := hBLoS
  obtain ⟨bLoIdx, gBLo, hBLoCall, _, hBLoAdapt, hBLoAt⟩ := decoded_func_of_mem d hkBLo
  rw [hBLoSame.name] at hBLoCall
  obtain ⟨kBHi, hkBHi, hBHiSame⟩ := hBHiS
  obtain ⟨bHiIdx, gBHi, hBHiCall, _, hBHiAdapt, hBHiAt⟩ := decoded_func_of_mem d hkBHi
  rw [hBHiSame.name] at hBHiCall
  let pos : BigPosCallees linked (translated linked rows) := {
    bigValCommonIdx := bvcIdx, bigValNatIdx := bvnIdx, bigCountIdx := bigCountIdx,
    bigLowIdx := bLoIdx, bigHighIdx := bHiIdx, numLowIdx := lowIdx, numHighIdx := highIdx,
    bigValCommonActual := kBVC, bigValNatActual := kBVN, bigLowActual := kBLo, bigHighActual := kBHi,
    bigValCommonFn := gBVC, bigValNatFn := gBVN, bigCountFn := gBigCount,
    bigLowFn := gBLo, bigHighFn := gBHi, numLowFn := gLow, numHighFn := gHigh,
    bigValCommonCall := hBVCCall, bigValNatCall := hBVNCall, bigCountCall := hBC,
    bigLowCall := hBLoCall, bigHighCall := hBHiCall, numLowCall := h3, numHighCall := h4,
    bigValCommonSame := hBVCSame, bigValNatSame := hBVNSame, bigLowSame := hBLoSame, bigHighSame := hBHiSame,
    bigValCommonAdapt := hBVCAdapt, bigValNatAdapt := hBVNAdapt, bigCountAdapt := hBCa,
    bigLowAdapt := hBLoAdapt, bigHighAdapt := hBHiAdapt, numLowAdapt := h3a, numHighAdapt := h4a,
    bigValCommonAt := hBVCAt, bigValNatAt := hBVNAt, bigCountAt := hBCf,
    bigLowAt := hBLoAt, bigHighAt := hBHiAt, numLowAt := h3f, numHighAt := h4f }
  exact ⟨pos, valStrIdx, lenIdx, bndIdx, expIdx, gValStr, gLen, gBnd, gExp,
    h1, h5, h6, h8, h1a, h1f, h5a, h5f, h6a, h6f, h8a, h8f⟩

open private validateBigNatural loadPositionParts from Fir.Wasm.Emit.ResidentString in
/-- Extract `BigPosCallees` plus the minimal `rawGet` callees from `Kept linked.functions rawGetGroup`
whenever `rawGetFunction` is present in `linked.functions`. -/
private theorem decode_rawGet_min {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (hKept : Kept linked.functions rawGetGroup)
    (hHead : ∃ h ∈ linked.functions, h.name = ResidentString.rawGetFunction.name) :
    ∃ (_ : BigPosCallees linked (translated linked rows)),
      ∃ valStrIdx valNatIdx lenIdx bndIdx decIdx expIdx widthIdx
        gValStr gValNat gLen gBnd gDec gExp gWidth,
        FirTalos.callIndex? linked (.declaration ResidentString.validateName) = some valStrIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentNumeric.validateNaturalName) = some valNatIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentString.byteLengthName) = some lenIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentString.isBoundaryName) = some bndIdx ∧
        FirTalos.callIndex? linked (.declaration (ResidentString.externalName `String.decodeChar)) = some decIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
        FirTalos.callIndex? linked (.declaration ResidentString.utf8WidthName) = some widthIdx ∧
        FirTalos.function linked ResidentString.validateFunction = .ok gValStr ∧
        (translated linked rows).funcs[valStrIdx]? = some gValStr ∧
        FirTalos.function linked ResidentNumeric.validateNaturalFunction = .ok gValNat ∧
        (translated linked rows).funcs[valNatIdx]? = some gValNat ∧
        FirTalos.function linked ResidentString.byteLengthFunction = .ok gLen ∧
        (translated linked rows).funcs[lenIdx]? = some gLen ∧
        FirTalos.function linked ResidentString.isBoundaryFunction = .ok gBnd ∧
        (translated linked rows).funcs[bndIdx]? = some gBnd ∧
        FirTalos.function linked ResidentString.decodeCharFunction = .ok gDec ∧
        (translated linked rows).funcs[decIdx]? = some gDec ∧
        FirTalos.function linked ResidentString.expectedAllocationFunction = .ok gExp ∧
        (translated linked rows).funcs[expIdx]? = some gExp ∧
        FirTalos.function linked ResidentString.utf8WidthFunction = .ok gWidth ∧
        (translated linked rows).funcs[widthIdx]? = some gWidth := by
  have step : ∀ {u : FwFunction} (v : FwFunction), u ∈ rawGetGroup → v ∈ rawGetGroup →
      (∃ k ∈ linked.functions, Same u k) →
      .declaration v.name ∈ FirTalos.Renaming.callees u.body →
      ∃ k ∈ linked.functions, Same v k := by
    intro u v _ hv ⟨k, hk, hSame⟩ hCal
    have hMemV := callee_mem_of_valid d.valid d.closed hk (hSame.body ▸ hCal)
    exact kept_has_member hKept hv hMemV
  have hHeadS := kept_has_member hKept (by simp [rawGetGroup, rawGetStringDeps]) hHead
  have hRawGetCallees : FirTalos.Renaming.callees ResidentString.rawGetFunction.body = [
      .declaration ResidentString.validateName,
      .declaration ResidentBigNumeric.validateNaturalName,
      .declaration ResidentBigNumeric.naturalCountName,
      .declaration ResidentNumeric.naturalLowName,
      .declaration ResidentNumeric.naturalHighName,
      .declaration ResidentString.byteLengthName,
      .declaration ResidentString.isBoundaryName,
      .declaration (ResidentString.externalName `String.decodeChar)] := by
    simp [ResidentString.rawGetFunction, validateBigNatural, loadPositionParts,
      FirTalos.Renaming.callees]
  have hValS := step ResidentString.validateFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, rawGetStringDeps]) hHeadS (by rw [hRawGetCallees]; simp [ResidentString.validateFunction])
  have hLenS := step ResidentString.byteLengthFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, rawGetStringDeps]) hHeadS (by rw [hRawGetCallees]; simp [ResidentString.byteLengthFunction])
  have hBndS := step ResidentString.isBoundaryFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, rawGetStringDeps]) hHeadS (by rw [hRawGetCallees]; simp [ResidentString.isBoundaryFunction])
  have hDecS := step ResidentString.decodeCharFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, rawGetStringDeps]) hHeadS (by rw [hRawGetCallees]; simp [ResidentString.decodeCharFunction])
  have hBVNS := step ResidentBigNumeric.validateNaturalFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, bigPosReadHelpers]) hHeadS (by rw [hRawGetCallees]; simp [ResidentBigNumeric.validateNaturalFunction])
  have hBCS := step ResidentBigNumeric.naturalCountFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, bigPosReadHelpers]) hHeadS (by rw [hRawGetCallees]; simp [ResidentBigNumeric.naturalCountFunction])
  have hNLoS := step ResidentNumeric.naturalLowFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, numReadHelpers]) hHeadS (by rw [hRawGetCallees]; simp [ResidentNumeric.naturalLowFunction])
  have hNHiS := step ResidentNumeric.naturalHighFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, numReadHelpers]) hHeadS (by rw [hRawGetCallees]; simp [ResidentNumeric.naturalHighFunction])
  have hExpS := step ResidentString.expectedAllocationFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, rawGetStringDeps]) hValS (by decide +kernel)
  have hNValS := step ResidentNumeric.validateNaturalFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, numReadHelpers]) hDecS (by decide +kernel)
  have hWidthS := step ResidentString.utf8WidthFunction (by simp [rawGetGroup, rawGetStringDeps])
    (by simp [rawGetGroup, rawGetStringDeps]) hDecS (by decide +kernel)
  have hBVCS := step ResidentBigNumeric.validateCommonFunction (by simp [rawGetGroup, bigPosReadHelpers])
    (by simp [rawGetGroup, bigPosReadHelpers]) hBVNS (by decide +kernel)
  have hBLoS := step ResidentBigNumeric.naturalLowFunction (by simp [rawGetGroup, bigPosReadHelpers])
    (by simp [rawGetGroup, bigPosReadHelpers]) hBVNS (by decide +kernel)
  have hBHiS := step ResidentBigNumeric.naturalHighFunction (by simp [rawGetGroup, bigPosReadHelpers])
    (by simp [rawGetGroup, bigPosReadHelpers]) hBVNS (by decide +kernel)
  have sigOf : ∀ {f : FwFunction}, (∃ k ∈ linked.functions, Same f k) →
      Fir.Wasm.Module.callSignature? linked (.declaration f.name) = some f.signature := by
    intro f ⟨k, hk, hs⟩; exact callSignature?_of_closed_same d.valid d.closed hk hs
  obtain ⟨valStrIdx, gValStr, h1, h1a, h1f⟩ :=
    decoded_helper_of_kept (f := ResidentString.validateFunction) d hValS
      (.inr (.inr (checkInstructions_validate d.hasMemory (sigOf hExpS))))
  obtain ⟨valNatIdx, gValNat, h2, h2a, h2f⟩ :=
    decoded_helper_of_kept (f := ResidentNumeric.validateNaturalFunction) d hNValS (.inr (.inl rfl))
  obtain ⟨lowIdx, gLow, h3, h3a, h3f⟩ :=
    decoded_helper_of_kept (f := ResidentNumeric.naturalLowFunction) d hNLoS (.inr (.inl rfl))
  obtain ⟨highIdx, gHigh, h4, h4a, h4f⟩ :=
    decoded_helper_of_kept (f := ResidentNumeric.naturalHighFunction) d hNHiS (.inr (.inl rfl))
  obtain ⟨lenIdx, gLen, h5, h5a, h5f⟩ :=
    decoded_helper_of_kept (f := ResidentString.byteLengthFunction) d hLenS (.inr (.inl rfl))
  obtain ⟨bndIdx, gBnd, h6, h6a, h6f⟩ :=
    decoded_helper_of_kept (f := ResidentString.isBoundaryFunction) d hBndS (.inr (.inl rfl))
  obtain ⟨expIdx, gExp, h8, h8a, h8f⟩ :=
    decoded_helper_of_kept (f := ResidentString.expectedAllocationFunction) d hExpS (.inl rfl)
  obtain ⟨widthIdx, gWidth, h9, h9a, h9f⟩ :=
    decoded_helper_of_kept (f := ResidentString.utf8WidthFunction) d hWidthS (.inr (.inl rfl))
  obtain ⟨decIdx, gDec, h7, h7a, h7f⟩ :=
    decoded_helper_of_kept (f := ResidentString.decodeCharFunction) d hDecS
      (.inr (.inr (checkInstructions_decodeChar d.hasMemory (sigOf hValS) (sigOf hNValS)
        (sigOf hNLoS) (sigOf hNHiS) (sigOf hLenS) (sigOf hWidthS))))
  obtain ⟨bigCountIdx, gBigCount, hBC, hBCa, hBCf⟩ :=
    decoded_helper_of_kept (f := ResidentBigNumeric.naturalCountFunction) d hBCS (.inr (.inl rfl))
  obtain ⟨kBVC, hkBVC, hBVCSame⟩ := hBVCS
  obtain ⟨bvcIdx, gBVC, hBVCCall, _, hBVCAdapt, hBVCAt⟩ := decoded_func_of_mem d hkBVC
  rw [hBVCSame.name] at hBVCCall
  obtain ⟨kBVN, hkBVN, hBVNSame⟩ := hBVNS
  obtain ⟨bvnIdx, gBVN, hBVNCall, _, hBVNAdapt, hBVNAt⟩ := decoded_func_of_mem d hkBVN
  rw [hBVNSame.name] at hBVNCall
  obtain ⟨kBLo, hkBLo, hBLoSame⟩ := hBLoS
  obtain ⟨bLoIdx, gBLo, hBLoCall, _, hBLoAdapt, hBLoAt⟩ := decoded_func_of_mem d hkBLo
  rw [hBLoSame.name] at hBLoCall
  obtain ⟨kBHi, hkBHi, hBHiSame⟩ := hBHiS
  obtain ⟨bHiIdx, gBHi, hBHiCall, _, hBHiAdapt, hBHiAt⟩ := decoded_func_of_mem d hkBHi
  rw [hBHiSame.name] at hBHiCall
  let pos : BigPosCallees linked (translated linked rows) := {
    bigValCommonIdx := bvcIdx, bigValNatIdx := bvnIdx, bigCountIdx := bigCountIdx,
    bigLowIdx := bLoIdx, bigHighIdx := bHiIdx, numLowIdx := lowIdx, numHighIdx := highIdx,
    bigValCommonActual := kBVC, bigValNatActual := kBVN, bigLowActual := kBLo, bigHighActual := kBHi,
    bigValCommonFn := gBVC, bigValNatFn := gBVN, bigCountFn := gBigCount,
    bigLowFn := gBLo, bigHighFn := gBHi, numLowFn := gLow, numHighFn := gHigh,
    bigValCommonCall := hBVCCall, bigValNatCall := hBVNCall, bigCountCall := hBC,
    bigLowCall := hBLoCall, bigHighCall := hBHiCall, numLowCall := h3, numHighCall := h4,
    bigValCommonSame := hBVCSame, bigValNatSame := hBVNSame, bigLowSame := hBLoSame, bigHighSame := hBHiSame,
    bigValCommonAdapt := hBVCAdapt, bigValNatAdapt := hBVNAdapt, bigCountAdapt := hBCa,
    bigLowAdapt := hBLoAdapt, bigHighAdapt := hBHiAdapt, numLowAdapt := h3a, numHighAdapt := h4a,
    bigValCommonAt := hBVCAt, bigValNatAt := hBVNAt, bigCountAt := hBCf,
    bigLowAt := hBLoAt, bigHighAt := hBHiAt, numLowAt := h3f, numHighAt := h4f }
  exact ⟨pos, valStrIdx, valNatIdx, lenIdx, bndIdx, decIdx, expIdx, widthIdx,
    gValStr, gValNat, gLen, gBnd, gDec, gExp, gWidth,
    h1, h2, h5, h6, h7, h8, h9,
    h1a, h1f, h2a, h2f, h5a, h5f, h6a, h6f, h7a, h7f, h8a, h8f, h9a, h9f⟩

/-- Derive the exact Wasm import signature and non-panic metadata from `ReadTyped` and
`compileBinaryArtifact`. -/
private theorem ReadTyped.importSig {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {art : BinaryArtifact} {n : Name} {srcImp : Fir.Wasm.Import}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : ReadTyped mod n)
    (impMem : srcImp ∈ art.source.imports)
    (key : srcImp.key = .external n) :
    srcImp.signature.params = #[.object, .tobject] ∧
    srcImp.signature.results = #[if n = ``String.Pos.Raw.get then .uint32 else .uint8] ∧
    (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false) := by
  obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled impMem key
  obtain ⟨hNotPanic, hParamTypes, _, hResType⟩ := typed.2 d found attr ext
  have dName : d.name = n := by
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
    have fieldsEq : expected = srcImp := by
      simpa [expected, meta_, Fir.Wasm.externalImport, types, hSig, ext] using imported
    have hSigEq : sig = srcImp.signature := congrArg Fir.Wasm.Import.signature fieldsEq
    have hMetaEq : srcImp.externalTypes? = some meta_ :=
      (congrArg Fir.Wasm.Import.externalTypes? fieldsEq).symm
    let rowTypes : ExternalTypes :=
      { params := d.params.toList.toArray.map (·.type), result := d.type,
        isPanicCore := Spec.isPanicCore d.name attr }
    have hRowSig : rowTypes.signature = .ok srcImp.signature := by
      have hInit : types.signature = .ok srcImp.signature := hSig.trans (congrArg Except.ok hSigEq)
      simpa [rowTypes, ExternalTypes.signature, types, Array.toArray_toList] using hInit
    obtain ⟨hParamAt, hParamSz, hResKinds⟩ :=
      externalTypes_signature_params_list (ps := d.params.toList) (resExpr := d.type)
        (isPanic := Spec.isPanicCore d.name attr) (sig := srcImp.signature) hRowSig
    have hLen : d.params.size = 2 := by
      have := congrArg List.length hParamTypes; simpa using this
    obtain ⟨p0, p1, hPs⟩ := array_to_two hLen
    have hList : d.params.toList = [p0, p1] := by rw [hPs]
    rw [hList] at hParamTypes hParamSz hParamAt
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hParamTypes
    have hP0 : srcImp.signature.params[0]? = some .object := by
      have h := hParamAt 0 p0 .object rfl hParamTypes.1
      simpa [impureTypeToAbiKind?] using h
    have hP1 : srcImp.signature.params[1]? = some .tobject := by
      have h := hParamAt 1 p1 .tobject rfl hParamTypes.2
      simpa [impureTypeToAbiKind?] using h
    have hParamsEq : srcImp.signature.params = #[.object, .tobject] := by
      obtain ⟨k0, k1, hk⟩ := array_to_two (by simpa using hParamSz : srcImp.signature.params.size = 2)
      rw [hk] at hP0 hP1
      have e0 : k0 = .object := Option.some.inj (by simpa using hP0)
      have e1 : k1 = .tobject := Option.some.inj (by simpa using hP1)
      rw [hk, e0, e1]
    have hResultsEq : srcImp.signature.results = #[if n = ``String.Pos.Raw.get then .uint32 else .uint8] := by
      rcases typed.1 with rfl | rfl
      · simp only [↓reduceIte] at hResType ⊢
        have hRK := hResKinds
        unfold Fir.Wasm.resultKinds at hRK
        rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type _ hResType] at hRK
        exact (Except.ok.inj hRK).symm
      · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
        simp only [hNe, ↓reduceIte] at hResType ⊢
        have hRK := hResKinds
        unfold Fir.Wasm.resultKinds at hRK
        rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type _ hResType] at hRK
        exact (Except.ok.inj hRK).symm
    refine ⟨hParamsEq, hResultsEq, fun t ht => ?_⟩
    cases Option.some.inj (hMetaEq.symm.trans ht)
    simp only [meta_, dName]; exact hNotPanic

/-- Minimal-group `ScalarHelperOperation` for `String.Pos.Raw.get` (uses only `rawGetGroup`). -/
private theorem rawGet_scalarOp {mod : Spec.Module} {art : BinaryArtifact} {hosted : HostedArtifact}
    {l : Nat} (hPriv : PrivateScalarImports mod)
    (hKept : Kept art.linked.functions rawGetGroup)
    (hHead : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawGetFunction.name)
    (hSigImp : ∀ srcImp, hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .external ``String.Pos.Raw.get →
      srcImp.signature.params = #[.object, .tobject] ∧
      srcImp.signature.results = #[.uint32] ∧
      (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false)) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.Pos.Raw.get l ResidentString.rawGetFunction := by
  intro rows decoded hosts d hSame hRes imp srcImp hOrig hAdaptImp hKey i actual adapted
    hSameFn hAdaptActual hFuncAt g hHeapStart R ends store V view full z
  obtain ⟨types, resOpt, host, hMeta, hResRow, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at hRes hOrig hKey
  obtain ⟨hParams, hResults, hNotPanic⟩ := hSigImp srcImp hOrig hKey
  have hResSome : resOpt = some .uint32 := by
    have hEq := hResRow.symm.trans hResults
    cases resOpt with
    | none => simp at hEq
    | some k => simpa using hEq
  subst hResSome
  have hOrd : types.isPanicCore = false := hNotPanic types hMeta
  let op : ExternalOperation := {
    name := ``String.Pos.Raw.get, paramTypes := types.params, resultType := types.result,
    signature := srcImp.signature, isPanicCore := types.isPanicCore }
  have hEnvAt : hosts.env.funcs[l]? = some (externalFn op .uint32) := by
    change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hHostAt]; simp only [Option.map_some, hHostFn]; rfl
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨pos, valStrIdx, valNatIdx, lenIdx, bndIdx, decIdx, expIdx, widthIdx,
    gValStr, gValNat, gLen, gBnd, gDec, gExp, gWidth,
    hC1, hC2, hC5, hC6, hC7, hC8, hC9,
    hA1, hF1, hA2, hF2, hA5, hF5, hA6, hF6, hA7, hF7, hA8, hF8, hA9, hF9⟩ :=
    decode_rawGet_min d hKept hHead
  have hRawGetAdapt : FirTalos.function art.linked ResidentString.rawGetFunction = .ok adapted := by
    have hTermOfRet : ∀ (f : FwFunction), f.body.getLast? = some .ret →
        FirTalos.functionTerminal art.linked f = [] := by
      intro f hLast
      unfold FirTalos.functionTerminal; dsimp only
      cases hChk : Fir.Wasm.checkInstructions
          { module := art.linked, function := f, locals := (f.params ++ f.locals).toList }
          (some []) f.body with
      | error _ => rfl
      | ok flow =>
        have hEq := Linker.functionTerminal_eq (m := art.linked) (f := f) ⟨flow, hChk⟩
        unfold FirTalos.functionTerminal at hEq; dsimp only at hEq
        rw [hChk] at hEq
        rw [hEq, Linker.terminal_eq, hLast]; simp [Linker.ends]
    exact function_of_same hSameFn hAdaptActual
      ((hTermOfRet ResidentString.rawGetFunction rfl).trans
        (hTermOfRet actual (by rw [hSameFn.body]; rfl)).symm)
  have hImpResultsLen : imp.results.length = 1 := by
    obtain ⟨_, _, hModEq⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have hMap : hosted.adapted.wasmModule.imports =
        hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports hModEq
    rw [hMap, List.getElem?_map, Array.getElem?_toList, hOrig] at hAdaptImp
    cases Option.some.inj hAdaptImp
    simp [FirTalos.importDecl, hResults]
  refine operation_helper hClosed (BinaryModel.translated_emitted d) hFuncAt hAdaptImp hEnvAt ?_ ?_
  · intro a a' b args vs tail rel hInv
    left
    have hInvCopy := hInv
    unfold externalFn externalStep at hInv; dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error _ => rw [hDec] at hInv; simp [trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      have hDecObj : decodePhysicalLanes 0 [AbiKind.object, .tobject] args = .ok lanes := by
        simpa [op, hParams] using hDec
      obtain ⟨ws, wp, hArgsEq, hLanesEq⟩ := decodePhysicalLanes_two_i32 rfl hDecObj
      have hLiveCall := LinkerNatArith.canonicalNatLive_of_return (m := mod)
        (tables := ClosureTables.ofModule hosted.symbolic)
        (store.pinned rel) hOrd hDec hInvCopy
      obtain ⟨q, h, am, hNameEq, hWf, hLive, hMemRel, hCanonNat, hVals⟩ := hLiveCall
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest op .uint32 lanes.toArray)
          a.host.runtime with
      | error _ => rw [hCallInv] at hInv; simp [trap] at hInv
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          unfold ConcreteExternalImpl.invoke at hCallInv
          cases hCall : a.host.externals.call (concreteExternalRequest op .uint32 lanes.toArray)
              a.host.runtime with
          | error _ => rw [hCall] at hCallInv; simp at hCallInv
          | ok resp =>
            rw [hCall] at hCallInv
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCallInv
            obtain ⟨rfl, rfl⟩ := hCallInv
            have hCallBase := LinkerNatArith.call_of_canonicalNatLive (m := mod)
              (tables := ClosureTables.ofModule hosted.symbolic)
              (by rwa [store.pinned rel] at hCall)
            have hArrEq : lanes.toArray.map ConcreteValue.ofLaneValue = #[.word32 ws, .word32 wp] := by
              rw [hLanesEq]; simp [ConcreteValue.ofLaneValue]
            simp only [hostedServices, concreteExternalRequest, op, hOrd, Bool.false_eq_true, ↓reduceIte,
              ExternalOracleReply] at hCallBase
            have hTargetEq : scalarExternalTarget mod ``String.Pos.Raw.get
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world =
                leafHost mod scalarTable q.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                  a.host.runtime.heap a.host.runtime.world := by
              have hQN : ``String.Pos.Raw.get = q.name := hNameEq
              rw [hQN]
              have hP := privateScalarImports_request_private hPriv hWf
              have hIO : (mod.metaOf q.name).publicIO = false := by
                obtain ⟨_, _, _, _, _, _, hPub, _, _⟩ := hWf; rw [hPub, hP]
              simp [scalarExternalTarget, withPublicHost, hIO]
            rw [hTargetEq] at hCallBase
            rcases leafHost_agrees mod scalarTable a.host.runtime.world hWf hLive hMemRel.heap hVals with
              ⟨r, _, hRef⟩ | ⟨c, _, hOk, hAns⟩
            · rw [hRef] at hCallBase; cases hCallBase
            · rw [hAns] at hCallBase
              obtain ⟨_, _, ⟨cArgs, tableVal, hContents, hTab, _, _, hValEq, hHeapEq, _, _⟩⟩ := leafMeaning_ok hOk
              have hTabGet : fn2 String.Pos.Raw.get cArgs = some tableVal := by
                have hQN : q.name = ``String.Pos.Raw.get := hNameEq.symm
                simpa [hQN, scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
                  word64Table, usizeTable, stringTable] using hTab
              have hArgsExtract : ∃ s p c2,
                  cArgs = [.leaf (.string s), c2] ∧
                  Leaf.read (α := String.Pos.Raw) c2 = some ⟨p⟩ ∧
                  tableVal = .scalar (.uint32 (String.Pos.Raw.get s ⟨p⟩).val) := by
                rcases cArgs with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩
                · simp [fn2, fn2?] at hTabGet
                · simp [fn2, fn2?] at hTabGet
                · cases h1 : Leaf.read (α := String) a1 with
                  | none => simp [fn2, fn2?, h1] at hTabGet
                  | some s =>
                    cases h2 : Leaf.read (α := String.Pos.Raw) a2 with
                    | none => simp [fn2, fn2?, h1, h2] at hTabGet
                    | some pr =>
                      simp [fn2, fn2?, h1, h2, Leaf.give] at hTabGet
                      cases a1 with
                      | leaf lo =>
                        cases lo with
                        | string s' =>
                          simp [Leaf.read] at h1; subst h1
                          exact ⟨s', pr.byteIdx, a2, rfl, h2, hTabGet.symm⟩
                        | _ => simp [Leaf.read] at h1
                      | _ => simp [Leaf.read] at h1
                · simp [fn2, fn2?] at hTabGet
              obtain ⟨s, p, c2, hCArgsEq, hReadP, hTabValEq⟩ := hArgsExtract
              have hCVal : c = .scalar (.uint32 (String.Pos.Raw.get s ⟨p⟩).val) := by
                rw [hTabValEq] at hValEq hHeapEq
                cases c with
                | scalar sc =>
                  simp only [build] at hValEq
                  have := Spec.Value.scalar.inj hValEq; subst this; rfl
                | erased | tagged _ _ => simp [build] at hValEq
                | leaf o =>
                  have hSz := congrArg Array.size hHeapEq
                  simp [build, Spec.alloc] at hSz
              subst hCVal
              simp only [answer, lane, Except.ok.injEq] at hCallBase
              subst resp
              rw [hArrEq] at hVals
              obtain ⟨t, hResMem, hMir⟩ := store.mirror rel
              obtain ⟨loc, cell, hCell, hLv, hObjStr, hMap, hRep⟩ :=
                unpack_string_and_canonical_pos hMir hMemRel.1 hMemRel.2.blocks hCanonNat hLive
                  hVals hContents ⟨c2, hCArgsEq, hReadP⟩
              have hStrAt : StringAt b.mem ws s :=
                stringAt_of_heapRel (BinaryModel.linkedReportFinish_ge_heapBase art.linked)
                  hResMem hMir hMemRel.2 hMemRel.1 hCell hLv hObjStr hMap
              have hRun := rawGet_runs (tail := tail) pos hClosed
                hC1 hC2 hC5 hC6 hC7
                hRawGetAdapt hFuncAt hA1 hF1 hA2 hF2 hA5 hF5 hA6 hF6 hA7 hF7
                ⟨expIdx, gExp, hC8, hA8, hF8⟩ ⟨widthIdx, gWidth, hC9, hA9, hF9⟩
                hResMem hStrAt hRep
              have hArgsRev : args.reverse ++ tail =
                  [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail := by
                rw [hArgsEq]; rfl
              rw [hArgsRev]
              obtain ⟨N, hN⟩ := hRun
              refine ⟨N, fun fuel hFuel => ?_⟩
              obtain ⟨out, b', hRunEq, rfl, rfl⟩ := hN fuel hFuel
              refine ⟨_, b', hRunEq, ?_, ?_⟩
              · simp [hImpResultsLen, ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32]
              · refine store.response rel rfl rfl ?_
                refine canonicalNatLive_observe_none ?_
                simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest,
                  op, hOrd, Bool.false_eq_true, ↓reduceIte]
                rw [hTargetEq, hAns]; rfl
        · simp [trap] at hInv
  · intro a a' b args tail msg rel hTrap hEnds
    exact (posRawRead_no_exhausted_trap hPriv (.inl rfl) hOrd (store.pinned rel) hTrap
      (store.exhausted a' hEnds)).elim

/-- Minimal-group `ScalarHelperOperation` for `String.Pos.Raw.isValid` (uses only `rawIsValidGroup`). -/
private theorem rawIsValid_scalarOp {mod : Spec.Module} {art : BinaryArtifact} {hosted : HostedArtifact}
    {l : Nat} (hPriv : PrivateScalarImports mod)
    (hKept : Kept art.linked.functions rawIsValidGroup)
    (hHead : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawIsValidFunction.name)
    (hSigImp : ∀ srcImp, hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .external ``String.Pos.Raw.isValid →
      srcImp.signature.params = #[.object, .tobject] ∧
      srcImp.signature.results = #[.uint8] ∧
      (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false)) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.Pos.Raw.isValid l ResidentString.rawIsValidFunction := by
  intro rows decoded hosts d hSame hRes imp srcImp hOrig hAdaptImp hKey i actual adapted
    hSameFn hAdaptActual hFuncAt g hHeapStart R ends store V view full z
  obtain ⟨types, resOpt, host, hMeta, hResRow, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at hRes hOrig hKey
  obtain ⟨hParams, hResults, hNotPanic⟩ := hSigImp srcImp hOrig hKey
  have hResSome : resOpt = some .uint8 := by
    have hEq := hResRow.symm.trans hResults
    cases resOpt with
    | none => simp at hEq
    | some k => simpa using hEq
  subst hResSome
  have hOrd : types.isPanicCore = false := hNotPanic types hMeta
  let op : ExternalOperation := {
    name := ``String.Pos.Raw.isValid, paramTypes := types.params, resultType := types.result,
    signature := srcImp.signature, isPanicCore := types.isPanicCore }
  have hEnvAt : hosts.env.funcs[l]? = some (externalFn op .uint8) := by
    change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hHostAt]; simp only [Option.map_some, hHostFn]; rfl
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨pos, valStrIdx, lenIdx, bndIdx, expIdx, gValStr, gLen, gBnd, gExp,
    hC1, hC5, hC6, hC8, hA1, hF1, hA5, hF5, hA6, hF6, hA8, hF8⟩ :=
    decode_rawIsValid_min d hKept hHead
  have hRawIsValidAdapt : FirTalos.function art.linked ResidentString.rawIsValidFunction = .ok adapted := by
    have hTermOfRet : ∀ (f : FwFunction), f.body.getLast? = some .ret →
        FirTalos.functionTerminal art.linked f = [] := by
      intro f hLast
      unfold FirTalos.functionTerminal; dsimp only
      cases hChk : Fir.Wasm.checkInstructions
          { module := art.linked, function := f, locals := (f.params ++ f.locals).toList }
          (some []) f.body with
      | error _ => rfl
      | ok flow =>
        have hEq := Linker.functionTerminal_eq (m := art.linked) (f := f) ⟨flow, hChk⟩
        unfold FirTalos.functionTerminal at hEq; dsimp only at hEq
        rw [hChk] at hEq
        rw [hEq, Linker.terminal_eq, hLast]; simp [Linker.ends]
    exact function_of_same hSameFn hAdaptActual
      ((hTermOfRet ResidentString.rawIsValidFunction rfl).trans
        (hTermOfRet actual (by rw [hSameFn.body]; rfl)).symm)
  have hImpResultsLen : imp.results.length = 1 := by
    obtain ⟨_, _, hModEq⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have hMap : hosted.adapted.wasmModule.imports =
        hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports hModEq
    rw [hMap, List.getElem?_map, Array.getElem?_toList, hOrig] at hAdaptImp
    cases Option.some.inj hAdaptImp
    simp [FirTalos.importDecl, hResults]
  refine operation_helper hClosed (BinaryModel.translated_emitted d) hFuncAt hAdaptImp hEnvAt ?_ ?_
  · intro a a' b args vs tail rel hInv
    left
    have hInvCopy := hInv
    unfold externalFn externalStep at hInv; dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error _ => rw [hDec] at hInv; simp [trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      have hDecObj : decodePhysicalLanes 0 [AbiKind.object, .tobject] args = .ok lanes := by
        simpa [op, hParams] using hDec
      obtain ⟨ws, wp, hArgsEq, hLanesEq⟩ := decodePhysicalLanes_two_i32 rfl hDecObj
      have hLiveCall := LinkerNatArith.canonicalNatLive_of_return (m := mod)
        (tables := ClosureTables.ofModule hosted.symbolic)
        (store.pinned rel) hOrd hDec hInvCopy
      obtain ⟨q, h, am, hNameEq, hWf, hLive, hMemRel, hCanonNat, hVals⟩ := hLiveCall
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest op .uint8 lanes.toArray)
          a.host.runtime with
      | error _ => rw [hCallInv] at hInv; simp [trap] at hInv
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          unfold ConcreteExternalImpl.invoke at hCallInv
          cases hCall : a.host.externals.call (concreteExternalRequest op .uint8 lanes.toArray)
              a.host.runtime with
          | error _ => rw [hCall] at hCallInv; simp at hCallInv
          | ok resp =>
            rw [hCall] at hCallInv
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCallInv
            obtain ⟨rfl, rfl⟩ := hCallInv
            have hCallBase := LinkerNatArith.call_of_canonicalNatLive (m := mod)
              (tables := ClosureTables.ofModule hosted.symbolic)
              (by rwa [store.pinned rel] at hCall)
            have hArrEq : lanes.toArray.map ConcreteValue.ofLaneValue = #[.word32 ws, .word32 wp] := by
              rw [hLanesEq]; simp [ConcreteValue.ofLaneValue]
            simp only [hostedServices, concreteExternalRequest, op, hOrd, Bool.false_eq_true, ↓reduceIte,
              ExternalOracleReply] at hCallBase
            have hTargetEq : scalarExternalTarget mod ``String.Pos.Raw.isValid
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world =
                leafHost mod scalarTable q.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                  a.host.runtime.heap a.host.runtime.world := by
              have hQN : ``String.Pos.Raw.isValid = q.name := hNameEq
              rw [hQN]
              have hP := privateScalarImports_request_private hPriv hWf
              have hIO : (mod.metaOf q.name).publicIO = false := by
                obtain ⟨_, _, _, _, _, _, hPub, _, _⟩ := hWf; rw [hPub, hP]
              simp [scalarExternalTarget, withPublicHost, hIO]
            rw [hTargetEq] at hCallBase
            rcases leafHost_agrees mod scalarTable a.host.runtime.world hWf hLive hMemRel.heap hVals with
              ⟨r, _, hRef⟩ | ⟨c, _, hOk, hAns⟩
            · rw [hRef] at hCallBase; cases hCallBase
            · rw [hAns] at hCallBase
              obtain ⟨_, _, ⟨cArgs, tableVal, hContents, hTab, _, _, hValEq, hHeapEq, _, _⟩⟩ := leafMeaning_ok hOk
              have hTabValid : fn2 String.Pos.Raw.isValid cArgs = some tableVal := by
                have hQN : q.name = ``String.Pos.Raw.isValid := hNameEq.symm
                simpa [hQN, scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
                  word64Table, usizeTable, stringTable] using hTab
              have hArgsExtract : ∃ s p c2,
                  cArgs = [.leaf (.string s), c2] ∧
                  Leaf.read (α := String.Pos.Raw) c2 = some ⟨p⟩ ∧
                  tableVal = .scalar (.uint8 (if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0)) := by
                rcases cArgs with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩
                · simp [fn2, fn2?] at hTabValid
                · simp [fn2, fn2?] at hTabValid
                · cases h1 : Leaf.read (α := String) a1 with
                  | none => simp [fn2, fn2?, h1] at hTabValid
                  | some s =>
                    cases h2 : Leaf.read (α := String.Pos.Raw) a2 with
                    | none => simp [fn2, fn2?, h1, h2] at hTabValid
                    | some pr =>
                      simp [fn2, fn2?, h1, h2, Leaf.give] at hTabValid
                      cases a1 with
                      | leaf lo =>
                        cases lo with
                        | string s' =>
                          simp [Leaf.read] at h1; subst h1
                          exact ⟨s', pr.byteIdx, a2, rfl, h2, by
                            rw [← hTabValid]; simp [String.Pos.Raw.isValid_eq_true_iff]⟩
                        | _ => simp [Leaf.read] at h1
                      | _ => simp [Leaf.read] at h1
                · simp [fn2, fn2?] at hTabValid
              obtain ⟨s, p, c2, hCArgsEq, hReadP, hTabValEq⟩ := hArgsExtract
              have hCVal : c = .scalar (.uint8 (if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0)) := by
                rw [hTabValEq] at hValEq hHeapEq
                cases c with
                | scalar sc =>
                  simp only [build] at hValEq
                  have := Spec.Value.scalar.inj hValEq; subst this; rfl
                | erased | tagged _ _ => simp [build] at hValEq
                | leaf o =>
                  have hSz := congrArg Array.size hHeapEq
                  simp [build, Spec.alloc] at hSz
              subst hCVal
              simp only [answer, lane, Except.ok.injEq] at hCallBase
              subst resp
              rw [hArrEq] at hVals
              obtain ⟨t, hResMem, hMir⟩ := store.mirror rel
              obtain ⟨loc, cell, hCell, hLv, hObjStr, hMap, hRep⟩ :=
                unpack_string_and_canonical_pos hMir hMemRel.1 hMemRel.2.blocks hCanonNat hLive
                  hVals hContents ⟨c2, hCArgsEq, hReadP⟩
              have hStrAt : StringAt b.mem ws s :=
                stringAt_of_heapRel (BinaryModel.linkedReportFinish_ge_heapBase art.linked)
                  hResMem hMir hMemRel.2 hMemRel.1 hCell hLv hObjStr hMap
              have hPages : 0 < b.mem.pages := by
                obtain ⟨_, hSH⟩ := hStrAt
                have hIn := hSH.inPages
                have hA := hSH.allocGe
                have hPB : wasmPageBytes = 65536 := rfl
                rw [hPB] at hIn; unfold align8 headerBytes at hA; omega
              have hRun := rawIsValid_runs (tail := tail) pos hClosed
                hC1 hC5 hC6 hC8
                hRawIsValidAdapt hFuncAt hA1 hF1 hA5 hF5 hA6 hF6 hA8 hF8
                hPages hResMem hStrAt hRep
              have hArgsRev : args.reverse ++ tail =
                  [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail := by
                rw [hArgsEq]; rfl
              rw [hArgsRev]
              obtain ⟨N, hN⟩ := hRun
              refine ⟨N, fun fuel hFuel => ?_⟩
              obtain ⟨out, b', hRunEq, rfl, rfl⟩ := hN fuel hFuel
              refine ⟨_, b', hRunEq, ?_, ?_⟩
              · cases String.Pos.Raw.isValid s ⟨p⟩ <;>
                  simp [hImpResultsLen, ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt8]
              · refine store.response rel rfl rfl ?_
                refine canonicalNatLive_observe_none ?_
                simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest,
                  op, hOrd, Bool.false_eq_true, ↓reduceIte]
                rw [hTargetEq, hAns]; rfl
        · simp [trap] at hInv
  · intro a a' b args tail msg rel hTrap hEnds
    exact (posRawRead_no_exhausted_trap hPriv (.inr rfl) hOrd (store.pinned rel) hTrap
      (store.exhausted a' hEnds)).elim

/-- **Complete unconditional `HelperEntry tablePrimitives tableHost` for `String.Pos.Raw.get`
and `String.Pos.Raw.isValid`.** Zero argument conditions in `covers`: `NaturalValidatorAdmission`
is derived unconditionally from `MemRel true` via `Numbers.natural_admission`. -/
noncomputable def entry : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ ReadTyped m n
  owns t := ∃ n, t = .declaration n ∧ IsPosRawReadDecl n
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, h.1⟩
  make := readMake
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro m n ⟨_, eq, h⟩; cases eq; exact h.1.not_flat
  ordinary := by rintro m n d attr ⟨_, eq, h⟩ found ext; cases eq; exact (h.2 d found attr ext).1
  free := by
    rintro _ _ _ _ ⟨d, rfl, hRead, _, rfl, rfl⟩ g mem
    rcases hRead with rfl | rfl
    · exact rawGetGroup_free g (by simpa [readGroup] using mem)
    · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
      exact rawIsValidGroup_free g (by simpa [readGroup, hNe] using mem)
  falls := by
    rintro _ _ _ _ ⟨_, _, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact served.related p t }
  installed := readInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, typed⟩ := covered
    have key : row.key = .external nm := by
      have eq' : targetOf art.source row = .declaration nm := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration nm := eq
    rw [teq] at made
    obtain ⟨_, e, hRead, _, call, rfl⟩ := made
    cases e
    obtain ⟨types, kind?, hostRow, _, _, _, hostAt, fn⟩ :=
      Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    refine mode.lift at_ hostAt ?_
    have shape : ∃ o : ExternalOperation, o.name = nm ∧
        (hostRow.function = externalVoidFn o ∨ ∃ k, hostRow.function = externalFn o k) := by
      cases kind? with
      | none => exact ⟨_, rfl, .inl fn⟩
      | some k => exact ⟨_, rfl, .inr ⟨k, fn⟩⟩
    obtain ⟨o, named, shape⟩ := shape
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ :=
      compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
    obtain ⟨k, actualFn, atIndex, memK, eqK, adaptK, funcK⟩ := decoded_func_of_callIndex site.bytes idx
    have hHeadMem : posRawHelper nm ∈ readGroup nm :=
      List.mem_of_head? (readGroup_head hRead)
    obtain ⟨_, there, move⟩ := moved (posRawHelper nm) hHeadMem ⟨k, memK, eqK⟩
    have hStillHead : Still (posRawHelper nm).body := by
      rcases hRead with rfl | rfl
      · simpa [posRawHelper] using rawGetGroup_still _ (by simp [rawGetGroup, rawGetStringDeps])
      · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
        simpa [posRawHelper, hNe] using
          rawIsValidGroup_still _ (by simp [rawIsValidGroup, rawIsValidStringDeps])
    obtain ⟨_, atIndex', sameHead⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed
      there (moved_same_of_still move hStillHead) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have base : heapBase ≤ start := store.allocating.startBase
    refine Operation.retarget
      (one := canonicalNatLiveTarget mod tables (scalarExternalTarget mod))
      (fun _ => True) store.scalar ?_ (fun _ => trivial) at_ hostAt shape ?_
    · intro a b rel args w
      obtain ⟨_, _, mir⟩ := (store.reading.store rel).memory
      rw [named]
      by_cases here : TypedCall mod tables nm args a.host.runtime.heap
      · left
        have thereCall := canonicalNatLive_of_typedCall mir base here
        have io : (mod.metaOf nm).publicIO = false := by
          obtain ⟨q', _, _, rfl, wf', _⟩ := here
          exact (request_private site.program wf').1
        simp [typedTarget, here, canonicalNatLiveTarget, thereCall, host_same hRead io]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩
    · intro R' ends' store' _
      rcases hRead with rfl | rfl
      · have hKept : Kept art.linked.functions rawGetGroup := by
          intro u hu present
          obtain ⟨h', hMem', hMv⟩ := moved u (by simpa [readGroup] using hu) present
          exact ⟨h', hMem', moved_same_of_still hMv (rawGetGroup_still u hu)⟩
        have hSigImp : ∀ srcImp, hosted.symbolic.imports[l]? = some srcImp →
            srcImp.key = .external ``String.Pos.Raw.get →
            srcImp.signature.params = #[.object, .tobject] ∧
            srcImp.signature.results = #[.uint32] ∧
            (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false) := by
          intro srcImp hAtI hKI
          have hMemI : srcImp ∈ art.source.imports := by
            rw [← site.imports.same]; exact Array.mem_of_getElem? hAtI
          simpa using typed.importSig site.program.accepted site.compiled hMemI hKI
        exact rawGet_scalarOp (art := seen art hosted) (hosted := hosted)
          site.program.priv hKept ⟨k, memK, eqK⟩ hSigImp
          site.bytes rfl site.resolved row orig at_ key sameHead adaptK funcK site.frontier store'
      · have hNe : (``String.Pos.Raw.isValid : Name) ≠ ``String.Pos.Raw.get := by decide
        have hKept : Kept art.linked.functions rawIsValidGroup := by
          intro u hu present
          obtain ⟨h', hMem', hMv⟩ := moved u (by simpa [readGroup, hNe] using hu) present
          exact ⟨h', hMem', moved_same_of_still hMv (rawIsValidGroup_still u hu)⟩
        have hSigImp : ∀ srcImp, hosted.symbolic.imports[l]? = some srcImp →
            srcImp.key = .external ``String.Pos.Raw.isValid →
            srcImp.signature.params = #[.object, .tobject] ∧
            srcImp.signature.results = #[.uint8] ∧
            (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false) := by
          intro srcImp hAtI hKI
          have hMemI : srcImp ∈ art.source.imports := by
            rw [← site.imports.same]; exact Array.mem_of_getElem? hAtI
          simpa [hNe] using typed.importSig site.program.accepted site.compiled hMemI hKI
        have sameHead' : Same ResidentString.rawIsValidFunction k := by
          simpa [posRawHelper, hNe] using sameHead
        have hHeadValid : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawIsValidFunction.name := by
          simpa [posRawHelper, hNe] using (⟨k, memK, eqK⟩ : ∃ h ∈ art.linked.functions, h.name = (posRawHelper ``String.Pos.Raw.isValid).name)
        exact rawIsValid_scalarOp (art := seen art hosted) (hosted := hosted)
          site.program.priv hKept hHeadValid hSigImp
          site.bytes rfl site.resolved row orig at_ key sameHead' adaptK funcK site.frontier store'

end EntrySide

end FirTalos.Linking.Joint.StringPosRaw
