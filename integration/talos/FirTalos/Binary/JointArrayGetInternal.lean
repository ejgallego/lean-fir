import Fir.Compiler.NumberAdmission
import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.JointReleased

/-!
# Joint-table entries for `Array.getInternalBorrowed` and `Array.getInternal`

Builds complete, unconditional `JointTable.HelperEntry tablePrimitives tableHostIn` entries
(with ZERO conditions on call arguments in `covers`) for the two `Nat`-indexed core array
element reads:

1. **`Array.getInternalBorrowed` (`getInternalBorrowedEntry`)**:
   - Unconditional `largeNaturals_of_memRel` from `MemRel true` (`Free.numbers`) discharges
     `LargeNaturals h` directly without adding any condition to `covers` or `TypedCall`.
   - Any represented array in 32-bit Wasm has `xs.size < 2^30 ≤ maxTaggedPayload`, so
     `Spec.inRange` (from `q.typed h = true`) + `LargeNaturals h` forces the `Nat` index
     argument to be a tagged immediate word (`k < xs.size`), discharging both `allLent` and
     the trusted helper's `idx >>> 1` unboxing.
   - Connects `LinkerArrayRead.getInternalBorrowed_helper_operation`,
     `arraysTrustedAvailable_installs_pure`, and `JointHelpers.retarget` via `HelperEntry.released`.
2. **`Array.getInternal` (`getInternalEntry` — owned, RC-retaining via `fir_inc_once`)**:
   - Connects `LinkerArrayRead.getInternalOwned_helper_operation`,
     `CoreHelperStays.compiled_incrementOnce_ships`, `ArrayRead.retarget_retaining`,
     `HelperStore.retaining`, and `arraysTrustedAvailable_installs_owned` via `HelperEntry.released`.
3. **Combined entry (`entry : HelperEntry tablePrimitives tableHostIn`)**:
   - `getInternalBorrowedEntry.union getInternalEntry`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayGetInternal

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerArrayRead FirTalos.Binary.LinkerStringRead
open FirTalos.Binary.CoreHelperStays
open FirTalos.ResidentArrayReads
open FirTalos.Linking.Joint
open FirTalos.Linking.Joint.ArrayRead (NoOtherArraySteps noOtherArraySteps_planInvariant
  noOtherArraySteps_start retarget_retaining)
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

/-! ## Section 1: `LargeNaturals` from `MemRel true` and shared typed-call extraction -/

/-- Every heap represented by `MemRel true` satisfies `LargeNaturals h` directly from
`Free.numbers` (`NumberShape`), with zero extra hypotheses. -/
theorem largeNaturals_of_memRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} (mem : MemRel true tables h s am) :
    LargeNaturals h := by
  intro l c n cell live isNatural
  obtain ⟨a, map, _, hdr, read, _, _, _⟩ := mem.heap.live l c cell live
  have shape := mem.2.numbers l c a hdr cell live map read
  simp only [isNatural, NumberShape] at shape
  exact shape.1

/-- `TypedCall` unconditionally refines `LargeLiveCall` for any declaration name, since
`MemRel true` already supplies `LargeNaturals h`. -/
theorem largeLiveCall_of_typedCall {m : Spec.Module} {tables : ClosureTables} {n : Name}
    {args : Array ConcreteValue} {s : MemoryState}
    (h : TypedCall m tables n args s) : LargeLiveCall m tables n args s := by
  obtain ⟨q, hp, am, eq, wf, _, live, _, mem, vals⟩ := h
  exact ⟨q, hp, am, eq, wf, live, largeNaturals_of_memRel mem, mem, vals⟩

/-- Target agreement between `largeLiveTarget ... (arrayHost mod)` and
`typedTarget ... (tableHost mod)` for any array read declaration. -/
theorem arrayRead_agrees_largeLive {m : Spec.Module} {tables : ClosureTables} {n : Name}
    (hRead : isArrayRead n = true) :
    AgreesAt (largeLiveTarget m tables (arrayHost m)) (typedTarget m tables (tableHost m)) n := by
  intro args s w
  by_cases here : TypedCall m tables n args s
  · left
    have there := largeLiveCall_of_typedCall here
    simp only [typedTarget, here, largeLiveTarget, there, ↓reduceIte, tableHost, hRead]
  · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩

/-- Any live array represented in 32-bit Wasm memory has size strictly below
`WordSize.bits32.maxTaggedPayload`, because each slot takes `target.semanticSlotBytes = 4`
bytes inside a `< 2^32`-byte allocation header. -/
private theorem array_size_lt_maxTagged {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {xs : Array (Spec.Value .bits32)}
    (mem : MemRel true tables h s am) (at_ : h[l]? = some c)
    (alive : c.live = true) (obj : c.object = .array xs) :
    xs.size ≤ WordSize.bits32.maxTaggedPayload := by
  obtain ⟨addr, _, _, hdr, _, _, _, rel⟩ := mem.heap.live l c at_ alive
  unfold ObjectRel at rel
  rw [obj] at rel
  obtain ⟨_, _, _, hLeCap, _, hAlloc, _⟩ := rel
  have hLt32 : hdr.allocationBytes.toNat < UInt32.size := UInt32.toNat_lt hdr.allocationBytes
  have hAllocGe : headerBytes + target.semanticSlotBytes * hdr.aux2.toNat ≤
      residentArrayAllocationBytes hdr.aux2.toNat := by
    unfold residentArrayAllocationBytes align8
    have : target.heapAlignment = 8 := rfl
    omega
  have hSlot : target.semanticSlotBytes = 4 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hMax : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
  rw [hAlloc] at hLt32
  rw [hSlot] at hAllocGe
  omega

/-- Shared typed-call extraction for `Array.getInternalBorrowed` and `Array.getInternal`:
proves the `Nat` index is an in-bounds tagged immediate (`k < xs.size`, `x2.loc? = none`),
the array element at `k` is a live `.tobject`-typed value, and `elementOf xs k = some v`. -/
private theorem getInternal_extract_typed {m : Spec.Module} {entry : Name} {tables : ClosureTables}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    {d : Spec.Decl} {attr : ExternAttrData} {a arr idx prf : Spec.Param}
    (prog : ProgramFacts m entry)
    (hName : q.name = `Array.getInternalBorrowed ∨ q.name = `Array.getInternal)
    (found : m.program.findDecl? q.name = some d)
    (ext : d.value = .extern attr) (quiet : Spec.isPanicCore q.name attr = false)
    (ps : d.params = #[a, arr, idx, prf])
    (hA : ImpureType.ofExpr? a.type = some .erased)
    (hPrf : ImpureType.ofExpr? prf.type = some .erased)
    (hRet : ImpureType.ofExpr? d.type = some .tobject)
    (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am) :
    ∃ (l : Spec.Location) (c : Spec.HeapCell .bits32) (xs : Array (Spec.Value .bits32))
      (k : Nat) (hk : k ≤ WordSize.bits32.maxTaggedPayload)
      (v x0 x3 : Spec.Value .bits32),
      q.args = #[x0, .object (.heap l), .object (.tagged k hk), x3] ∧
      x0.loc? = none ∧ x3.loc? = none ∧
      h[l]? = some c ∧ c.live = true ∧ c.object = .array xs ∧
      elementOf xs k = some v ∧
      q.params = #[a, arr, idx, prf] ∧ q.result = .tobject ∧
      q.resultMode = (if q.name == `Array.getInternalBorrowed then .borrowed else .owned) ∧
      LiveValue h v := by
  obtain ⟨_, d', found', _, params, result, io, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have pub : q.publicIO = false := io.symm.trans (prog.priv _ d found _ ext quiet)
  have resMode : q.resultMode = (if q.name == `Array.getInternalBorrowed then .borrowed else .owned) := by
    rw [← mode, (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found]
    rcases hName with hN | hN <;> (rw [hN]; rfl)
  have res : q.result = .tobject := Option.some.inj (result.symm.trans hRet)
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  rw [params, ps] at size each
  obtain ⟨x0, x1, x2, x3, hArgs⟩ : ∃ x0 x1 x2 x3, q.args = #[x0, x1, x2, x3] := by
    rcases eq : q.args with ⟨ls⟩
    rw [eq] at size
    match ls, size with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have chkErased : ∀ p v, (p, v) ∈ (q.params.toList.zip q.args.toList) →
      ImpureType.ofExpr? p.type = some .erased → v.loc? = none := by
    intro p v hMem hE
    rw [params, ps] at hMem
    obtain ⟨_, _, ety, chk⟩ := each (p, v) hMem
    cases Option.some.inj (hE.symm.trans ety)
    cases v with
    | object r => cases r <;> simp [Spec.checkedValue, Spec.ensure, Spec.Value.loc?] at chk ⊢; cases chk
    | _ => rfl
  have hx0 : x0.loc? = none := chkErased a x0 (by simp [params, ps, hArgs]) hA
  have hx3 : x3.loc? = none := chkErased prf x3 (by simp [params, ps, hArgs]) hPrf
  have hTyped' : Spec.ArgType.admits h x1 .array = true ∧
      Spec.ArgType.admits h x2 .nat = true ∧
      Spec.inRange h [x0, x1, x2, x3] = true := by
    unfold Spec.Request.typed at typed
    have hArgT : Spec.argTypes .bits32 q.name = some [.any, .array, .nat, .any] := by
      rcases hName with hN | hN <;> (rw [hN]; rfl)
    have hProved : Spec.provedIndex q.name = true := by
      rcases hName with hN | hN <;> (rw [hN]; rfl)
    rw [pub, hArgT, hProved, hArgs] at typed
    simp only [Bool.false_or, Bool.and_eq_true, Bool.not_true, List.zip_cons_cons,
      List.zip_nil_right, List.all_cons, List.all_nil] at typed
    exact ⟨typed.1.1.2.2.1, typed.1.1.2.2.2.1, typed.1.2⟩
  obtain ⟨l, c, xs, rfl, at_, obj⟩ :
      ∃ l c xs, x1 = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .array xs := by
    have hAdm := hTyped'.1
    unfold Spec.ArgType.admits Spec.ArgType.admits.kind at hAdm
    cases x1 with
    | object r =>
      cases r with
      | heap l =>
        cases at_ : h[l]? with
        | none => simp [at_] at hAdm
        | some c =>
          cases obj : c.object with
          | array xs => exact ⟨l, c, xs, rfl, at_, obj⟩
          | _ => simp [at_, obj] at hAdm
      | _ => simp at hAdm
    | _ => simp at hAdm
  have alive : c.live = true := by
    obtain ⟨c', at', live'⟩ := live l (.root (v := .object (.heap l)) (by simp [hArgs]) rfl)
    cases at_.symm.trans at'
    exact live'
  have hSizeBound : xs.size ≤ WordSize.bits32.maxTaggedPayload :=
    array_size_lt_maxTagged mem at_ alive obj
  cases c with
  | mk objC rcC persC frzC liveC =>
    simp only at obj alive
    subst obj; subst alive
    obtain ⟨k, hk, rfl, hLt⟩ : ∃ (k : Nat) (hk : k ≤ WordSize.bits32.maxTaggedPayload),
        x2 = .object (.tagged k hk) ∧ k < xs.size := by
      have hAdm2 := hTyped'.2.1
      have hRange := hTyped'.2.2
      cases x2 with
      | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm2
      | object r =>
        cases r with
        | tagged k hk =>
          simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, at_, decide_eq_true_eq] at hRange
          exact ⟨k, hk, rfl, hRange⟩
        | heap l2 =>
          unfold Spec.ArgType.admits Spec.ArgType.admits.kind at hAdm2
          cases at2 : h[l2]? with
          | none => simp [at2] at hAdm2
          | some c2 =>
            cases obj2 : c2.object with
            | natural k =>
              have alive2 : c2.live = true := by
                obtain ⟨c2', at2', live2'⟩ := live l2 (.root (v := .object (.heap l2)) (by simp [hArgs]) rfl)
                cases at2.symm.trans at2'
                exact live2'
              have hBig := largeNaturals_of_memRel mem l2 c2 k at2 alive2 obj2
              cases c2 with
              | mk objC2 rcC2 persC2 frzC2 liveC2 =>
                simp only at obj2 alive2
                subst obj2; subst alive2
                simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, at_, at2,
                  decide_eq_true_eq] at hRange
                omega
            | _ => simp [at2, obj2] at hAdm2
    have hAtElem : xs[k]? = some (xs[k]'hLt) := Array.getElem?_eq_getElem hLt
    have hElemWord : (xs[k]'hLt).matchesType .tobject = true := by
      obtain ⟨addr, _, _, hdr, _, _, _, rel⟩ := mem.heap.live l _ at_ rfl
      unfold ObjectRel at rel
      obtain ⟨_, _, _, _, _, _, words⟩ := rel
      obtain ⟨w, _, val⟩ := words k _ hAtElem
      generalize xs[k]'hLt = elem at val ⊢
      cases val <;> rfl
    have hElemOf : elementOf xs k = some (xs[k]'hLt) := by
      simp [elementOf, hAtElem, hElemWord]
    have hLiveV : LiveValue h (xs[k]'hLt) := by
      intro lv hLoc
      have hRoot : Spec.Reachable h q.args l := .root (v := .object (.heap l)) (by simp [hArgs]) rfl
      have hField : Spec.Reachable h q.args lv :=
        .field hRoot at_ rfl (Array.getElem_mem hLt) hLoc
      exact live lv hField
    exact ⟨l, _, xs, k, hk, xs[k]'hLt, x0, x3, hArgs, hx0, hx3, at_, rfl, rfl, hElemOf,
      params.trans ps, res, resMode, hLiveV⟩

/-! ## Section 2: `Array.getInternalBorrowed` (`getInternalBorrowedEntry`) -/

/-- Signature-only typing predicate for `Array.getInternalBorrowed` (zero argument conditions). -/
def GetInternalBorrowedTyped (m : Spec.Module) (n : Name) : Prop :=
  n = `Array.getInternalBorrowed ∧ ∃ d attr a arr idx prf, m.program.findDecl? n = some d ∧
    d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params = #[a, arr, idx, prf] ∧ ImpureType.ofExpr? a.type = some .erased ∧
    arr.borrow = true ∧ ImpureType.ofExpr? idx.type = some .tobject ∧
    ImpureType.ofExpr? prf.type = some .erased ∧ ImpureType.ofExpr? d.type = some .tobject

theorem getInternalBorrowed_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap}
    (t : GetInternalBorrowedTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am) :
    ∃ v, ∀ w, tablePrimitives.meaning q h w = .ok v h w none := by
  obtain ⟨name, d, attr, a, arr, idx, prf, found, ext, quiet, ps, hA, hArr, _, hPrf, hRet⟩ := t
  obtain ⟨l, c, xs, k, hk, v, x0, x3, hArgs, hx0, hx3, at_, alive, obj, hElemOf,
    hPs, hRes, hMode, _⟩ :=
    getInternal_extract_typed prog (.inl name) found ext quiet ps hA hPrf hRet wf typed live mem
  have arrFound : arrayAt h (.object (.heap l)) = some xs := by
    obtain ⟨_, _, _, _⟩ := c; simp only at alive obj; subst alive obj; simp only [arrayAt, at_]
  refine ⟨v, fun w => ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, name,
    show isArrayRead `Array.getInternalBorrowed = true from rfl, ↓reduceIte]
  show arrayMeaning q h w = _
  have hx2 : (Spec.Value.object (.tagged k hk) : Spec.Value .bits32).loc? = none := rfl
  simp [arrayMeaning, allLent, hPs, hArgs, hx0, hx2, hx3, hArr, name, readOp, find,
    sourceReader, arrFound, content, position, admits, hMode, hRes, finish]
  rw [hElemOf]; rfl

private theorem getInternalBorrowed_host_keeps {m : Spec.Module} {args : Array ConcreteValue}
    {s t : MemoryState} {w z : Nat} {x : ConcreteValue} {e : Option Observed}
    (ok : arrayHost m `Array.getInternalBorrowed args s w = .ok x t z e) : t = s := by
  unfold arrayHost at ok
  split at ok; · cases ok
  split at ok; case isFalse => cases ok
  split at ok; · cases ok
  next d _ _ _ r eq =>
  split at ok; case isFalse => cases ok
  have item : ∃ v rep, r = .item true v rep := by
    rw [show readOp `Array.getInternalBorrowed = some (.get true) from rfl] at eq
    simp only [Option.bind_some] at eq
    rcases hZ : d.params.toList.zip args.toList with
      _ | ⟨_, _ | ⟨⟨p, xs⟩, _ | ⟨⟨q, i⟩, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
      simp [find, hZ] at eq
    cases hA : (hostReader s).array p xs with
    | none => simp [hA] at eq
    | some a =>
      cases hK : (hostReader s).index q i with
      | none => simp [hA, hK] at eq
      | some k =>
        simp only [hA, hK] at eq
        obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp eq.2
        exact ⟨v, none, rfl⟩
  obtain ⟨v, rep, rfl⟩ := item
  simp only [arrayAnswer, TargetReply.ok.injEq] at ok
  exact ok.2.1.symm

theorem getInternalBorrowed_served :
    Served tablePrimitives tableHost GetInternalBorrowedTyped where
  total w prog t wf typed live _ mem :=
    let ⟨_, eq⟩ := getInternalBorrowed_answers prog t wf typed live mem; ⟨_, _, eq w⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live _ mem vals ok := by
    have eq' : tablePrimitives.meaning q h w = arrayMeaning q h w := by
      simp only [tablePrimitives, Contract.Primitives.select, t.1,
        show isArrayRead `Array.getInternalBorrowed = true from rfl, ↓reduceIte]
      rfl
    have host : tableHost m q.name args s w = arrayHost m q.name args s w := by
      simp only [tableHost, t.1, show isArrayRead `Array.getInternalBorrowed = true from rfl, ↓reduceIte]
    rcases arrayHost_agrees m w wf live mem.heap vals with
      ⟨r, src, _⟩ | ⟨v', k, r, x, t', src, tgt, _, _, val, _⟩
    · rw [← eq', ok] at src; cases src
    · obtain ⟨v0, known⟩ := getInternalBorrowed_answers prog t wf typed live mem
      have ok' := (known w).symm.trans ok
      cases ok'
      rw [← eq', ok] at src
      cases src
      have same := getInternalBorrowed_host_keeps (t.1 ▸ tgt)
      subst same
      exact .inr ⟨x, t', am, host.trans tgt, Nat.le_refl _, .refl _, mem, val, Nat.le_refl _, Nat.le_add_right _ _⟩

/-- Linker installation for `Array.getInternalBorrowed` (`trustedGetBorrowed`) under
`NoOtherArraySteps`. -/
def getInternalBorrowedInstalled :
    HelperInstalled (fun t => t = .declaration `Array.getInternalBorrowed)
      (fun _ t p fs => t = .declaration `Array.getInternalBorrowed ∧
        p = [.call (.declaration trustedGetBorrowed.name)] ∧ fs = [trustedGetBorrowed]) :=
  .of_steps NoOtherArraySteps (fun _ _ _ => True) noOtherArraySteps_planInvariant (fun _ => .any)
    (fun ok install front => ⟨noOtherArraySteps_start ok install front, trivial⟩)
    (by
      rintro source _ rfl s nc light ss m out ready run
      obtain ⟨hNo1, hNo2, hNo3⟩ := ready s (List.mem_cons_self ..)
      by_cases h4 : s = .arraysTrustedAvailable
      · subst h4
        rcases arraysTrustedAvailable_installs_pure (.inr (.inr (.inr rfl))) m out run with
          slots | ⟨f, hf, root, _, slots⟩
        · refine ⟨_, .inl rfl, fun i g at_ cells => ?_⟩
          obtain ⟨k, there, slot⟩ := slots i g at_
          exact ⟨k, there, (slot cells).2⟩
        · have hEqF : f = trustedGetBorrowed := by
            rcases hf with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨_, rfl⟩
            · exact absurd hBad (by decide)
            · exact absurd hBad (by decide)
            · exact absurd hBad (by decide)
            · rfl
          subst hEqF
          refine ⟨_, .inr ⟨[trustedGetBorrowed], ⟨rfl, rfl, rfl⟩, by simpa using root, ?_⟩,
            fun i g at_ cells => ?_⟩
          · simp [Calls, CallsOne]
          · obtain ⟨k, there, slot⟩ := slots i g at_
            exact ⟨k, there, (slot cells).2⟩
      · have slots := arrayRead_other_step_slots_id (.inl (.inr (.inr (.inr rfl))))
          nc light hNo1 hNo2 hNo3 h4 run
        refine ⟨_, .inl rfl, fun i g at_ cells => ?_⟩
        obtain ⟨k, there, slot⟩ := slots i g at_
        exact ⟨k, there, (slot cells).2⟩)
    (by
      rintro source t p fs x _ ⟨_, _, rfl⟩ _ there
      exact there trustedGetBorrowed rfl)

/-- Complete unconditional `HelperEntry tablePrimitives tableHost` for `Array.getInternalBorrowed`. -/
noncomputable def getInternalBorrowedEntryHost : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ GetInternalBorrowedTyped m n
  owns t := t = .declaration `Array.getInternalBorrowed
  owned := fun ⟨_, eq, t⟩ => eq.trans (congrArg CallTarget.declaration t.1)
  make _ t p fs := t = .declaration `Array.getInternalBorrowed ∧
    p = [.call (.declaration trustedGetBorrowed.name)] ∧ fs = [trustedGetBorrowed]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro m n ⟨_, eq, h, _⟩; cases eq; subst h; rintro ⟨s, hEq⟩; cases hEq
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, _, _, _, found', ext', ok, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases ext'.symm.trans ext
    exact ok
  free := by
    rintro _ _ _ _ ⟨_, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact trustedGetBorrowed_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact getInternalBorrowed_served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact getInternalBorrowed_served.related p t }
  installed := getInternalBorrowedInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, typed⟩ := covered
    have hNm : nm = `Array.getInternalBorrowed := typed.1
    subst hNm
    have key : row.key = .external `Array.getInternalBorrowed := by
      have eq' : targetOf art.source row = .declaration `Array.getInternalBorrowed := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    rw [eq] at made
    obtain ⟨_, call, rfl⟩ := made
    obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    refine mode.lift at_ hostAt ?_
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨_, there, move⟩ := moved trustedGetBorrowed (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move trustedGetBorrowed_invariants.still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    obtain ⟨_, dDecl, attr, a, arr, idxP, prf, found, ext, core, ps, _, _, hIdx, _, ret⟩ := typed
    have hOp : ScalarHelperOperation (seen art hosted) hosted
        (largeLiveTarget mod tables (arrayHost mod)) `Array.getInternalBorrowed l trustedGetBorrowed := by
      refine getInternalBorrowed_helper_operation ?_ ?_
      · intro d' found'
        cases Option.some.inj (found.symm.trans found')
        simp [ps, paramType, hIdx]
      · show hosted.symbolic.imports.all getInternalBorrowedImport = true
        rw [site.imports.same]
        refine getInternalBorrowedImport_of_source site.program.accepted site.compiled fun d' attr' found' ext' => ?_
        cases Option.some.inj (found.symm.trans found')
        cases ext.symm.trans ext'
        exact ⟨core, ret⟩
    exact retarget (arrayRead_agrees_largeLive (by rfl)) hOp
      site.bytes rfl site.resolved row orig at_ key same adapt func site.frontier store.scalar

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn`** for
`Array.getInternalBorrowed` (ZERO extra premises). -/
noncomputable def getInternalBorrowedEntry : HelperEntry tablePrimitives tableHostIn :=
  getInternalBorrowedEntryHost.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun _ _ ⟨_, eq, t⟩ _ _ _ => by cases eq; exact .inl (by rw [t.1]; rfl))

/-! ## Section 3: `Array.getInternal` (owned, RC-retaining via `fir_inc_once`) -/

/-- Signature-only typing predicate for owned `Array.getInternal` (zero argument conditions). -/
def GetInternalTyped (m : Spec.Module) (n : Name) : Prop :=
  n = `Array.getInternal ∧ ∃ d attr a arr idx prf, m.program.findDecl? n = some d ∧
    d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params = #[a, arr, idx, prf] ∧ ImpureType.ofExpr? a.type = some .erased ∧
    arr.borrow = true ∧ ImpureType.ofExpr? idx.type = some .tobject ∧
    ImpureType.ofExpr? prf.type = some .erased ∧ ImpureType.ofExpr? d.type = some .tobject

theorem getInternal_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap}
    (t : GetInternalTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am) :
    ∃ v h', v.matchesType .tobject = true ∧ Spec.retains h v 1 true = .ok h' ∧
      ∀ w, tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨name, d, attr, a, arr, idx, prf, found, ext, quiet, ps, hA, hArr, _, hPrf, hRet⟩ := t
  obtain ⟨l, c, xs, k, hk, v, x0, x3, hArgs, hx0, hx3, at_, alive, obj, hElemOf,
    hPs, hRes, hMode, hLiveV⟩ :=
    getInternal_extract_typed prog (.inr name) found ext quiet ps hA hPrf hRet wf typed live mem
  have arrFound : arrayAt h (.object (.heap l)) = some xs := by
    obtain ⟨_, _, _, _⟩ := c; simp only at alive obj; subst alive obj; simp only [arrayAt, at_]
  have hWord : v.matchesType .tobject = true := (elementOf_some hElemOf).2
  obtain ⟨h', hRetOk⟩ : ∃ h', Spec.retains h v 1 true = .ok h' := by
    cases v with
    | erased => exact ⟨h, rfl⟩
    | scalar _ => cases hWord
    | object r =>
      cases r with
      | tagged _ _ => exact ⟨h, rfl⟩
      | heap lv =>
        obtain ⟨cv, hCv, hLv⟩ := hLiveV lv rfl
        rw [retains_cell, hCv]
        simp only [hLv, ↓reduceIte]
        exact ⟨_, rfl⟩
  refine ⟨v, h', hWord, hRetOk, fun w => ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, name,
    show isArrayRead `Array.getInternal = true from rfl, ↓reduceIte]
  show arrayMeaning q h w = _
  have hx2 : (Spec.Value.object (.tagged k hk) : Spec.Value .bits32).loc? = none := rfl
  simp [arrayMeaning, allLent, hPs, hArgs, hx0, hx2, hx3, hArr, name, readOp, find,
    sourceReader, arrFound, content, position, admits, hMode, hRes, finish]
  rw [hElemOf]
  simp [hRetOk]

private theorem getInternal_host_inc {m : Spec.Module} {args : Array ConcreteValue}
    {s t : MemoryState} {w z : Nat} {x : ConcreteValue} {e : Option Observed}
    (ok : arrayHost m `Array.getInternal args s w = .ok x t z e) :
    ∃ a : Word32, x = .word32 a ∧ incrementReference s a 1 true = .ok t ∧ t.released = s.released := by
  unfold arrayHost at ok
  split at ok; · cases ok
  split at ok; case isFalse => cases ok
  split at ok; · cases ok
  next d _ _ _ r eq =>
  split at ok; case isFalse => cases ok
  have item : ∃ v rep, r = .item false v rep := by
    rw [show readOp `Array.getInternal = some (.get false) from rfl] at eq
    simp only [Option.bind_some] at eq
    rcases hZ : d.params.toList.zip args.toList with
      _ | ⟨_, _ | ⟨⟨p, xs⟩, _ | ⟨⟨q, i⟩, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
      simp [find, hZ] at eq
    cases hA : (hostReader s).array p xs with
    | none => simp [hA] at eq
    | some a =>
      cases hK : (hostReader s).index q i with
      | none => simp [hA, hK] at eq
      | some k =>
        simp only [hA, hK] at eq
        obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp eq.2
        exact ⟨v, none, rfl⟩
  obtain ⟨v, rep, rfl⟩ := item
  cases v with
  | word32 a =>
    simp only [arrayAnswer] at ok
    cases inc : incrementReference s a 1 true with
    | error _ => rw [inc] at ok; cases ok
    | ok t' =>
      rw [inc] at ok
      injection ok with hx ht _ _
      subst hx ht
      have hRel : t'.released = s.released := by
        unfold incrementReference at inc
        split at inc
        · split at inc <;> cases inc; rfl
        · cases read : liftMemory (s.readLiveHeader a) with
          | error _ => simp [read, bind, Except.bind] at inc
          | ok hdr =>
            simp only [read, bind, Except.bind] at inc
            split at inc
            · split at inc <;> cases inc; rfl
            · split at inc
              · cases inc; rfl
              · split at inc <;>
                · unfold writeLiveHeader at inc
                  simp only [bind, Except.bind, pure, Except.pure] at inc
                  split at inc
                  · cases inc
                  · cases inc; rfl
        · split at inc <;> cases inc; rfl
        · cases inc
      exact ⟨a, rfl, inc, hRel⟩
  | _ => simp [arrayAnswer] at ok

theorem getInternal_served : Served tablePrimitives tableHost GetInternalTyped where
  total w prog t wf typed live _ mem :=
    let ⟨_, _, _, _, eq⟩ := getInternal_answers prog t wf typed live mem; ⟨_, _, eq w⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live _ mem vals ok := by
    have eq' : tablePrimitives.meaning q h w = arrayMeaning q h w := by
      simp only [tablePrimitives, Contract.Primitives.select, t.1,
        show isArrayRead `Array.getInternal = true from rfl, ↓reduceIte]
      rfl
    have host : tableHost m q.name args s w = arrayHost m q.name args s w := by
      simp only [tableHost, t.1, show isArrayRead `Array.getInternal = true from rfl, ↓reduceIte]
    rcases arrayHost_agrees m w wf live mem.heap vals with
      ⟨r, src, _⟩ | ⟨v', k, r, x, t', src, tgt, hSz, hHeap', hVal, hCur, hBytes⟩
    · rw [← eq', ok] at src; cases src
    · obtain ⟨v0, h0, hWord, hRetOk, known⟩ := getInternal_answers prog t wf typed live mem
      have ok' := (known w).symm.trans ok
      cases ok'
      rw [← eq', ok] at src
      cases src
      obtain ⟨a, rfl, hInc, hRelEq⟩ := getInternal_host_inc (t.1 ▸ tgt)
      have hObj : SpecObjectRel am a v := by
        cases hVal with
        | heap l _ hMap hCls => exact .heap l _ hMap hCls
        | tagged n p => exact .tagged n p
        | erased => exact .erased
        | uint8 _ | uint16 _ | uint32 _ | usize _ => cases hWord
      obtain ⟨t'', hInc'', _, _, hFree'⟩ :=
        mem.heap.inc_value_with (I := fun h s' => Free s.released h s' am)
          Free.stable mem.2 hObj hRetOk
      cases hInc.symm.trans hInc''
      have hMem' : MemRel true tables h' t' am := ⟨hHeap', by rw [hRelEq]; exact hFree'⟩
      refine .inr ⟨.word32 a, t', am, host.trans tgt, by omega, .refl _, hMem', hVal,
        by omega, by omega⟩

/-- Linker installation for owned `Array.getInternal` (`trustedGetOwned`) under
`NoOtherArraySteps`. -/
def getInternalInstalled :
    HelperInstalled (fun t => t = .declaration `Array.getInternal)
      (fun _ t p fs => t = .declaration `Array.getInternal ∧
        p = [.call (.declaration trustedGetOwned.name)] ∧ fs = [trustedGetOwned]) :=
  .of_steps NoOtherArraySteps (fun _ _ _ => True) noOtherArraySteps_planInvariant (fun _ => .any)
    (fun ok install front => ⟨noOtherArraySteps_start ok install front, trivial⟩)
    (by
      rintro source _ rfl s nc light ss m out ready run
      obtain ⟨hNo1, hNo2, hNo3⟩ := ready s (List.mem_cons_self ..)
      by_cases h4 : s = .arraysTrustedAvailable
      · subst h4
        rcases arraysTrustedAvailable_installs_owned (.inr rfl) run with
          slots | ⟨f, hf, root, _, slots⟩
        · refine ⟨_, .inl rfl, fun i g at_ cells => ?_⟩
          obtain ⟨k, there, slot⟩ := slots i g at_
          exact ⟨k, there, (slot cells).2⟩
        · have hEqF : f = trustedGetOwned := by
            rcases hf with ⟨hBad, _⟩ | ⟨_, rfl⟩
            · exact absurd hBad (by decide)
            · rfl
          subst hEqF
          refine ⟨_, .inr ⟨[trustedGetOwned], ⟨rfl, rfl, rfl⟩, by simpa using root, ?_⟩,
            fun i g at_ cells => ?_⟩
          · simp [Calls, CallsOne]
          · obtain ⟨k, there, slot⟩ := slots i g at_
            exact ⟨k, there, (slot cells).2⟩
      · have slots := arrayRead_other_step_slots_id (.inr (.inr rfl)) nc light hNo1 hNo2 hNo3 h4 run
        refine ⟨_, .inl rfl, fun i g at_ cells => ?_⟩
        obtain ⟨k, there, slot⟩ := slots i g at_
        exact ⟨k, there, (slot cells).2⟩)
    (by
      rintro source t p fs x _ ⟨_, _, rfl⟩ _ there
      exact there trustedGetOwned rfl)

/-- Complete unconditional `HelperEntry tablePrimitives tableHost` for owned `Array.getInternal`
(RC-retaining via `fir_inc_once`). -/
noncomputable def getInternalEntryHost : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ GetInternalTyped m n
  owns t := t = .declaration `Array.getInternal
  owned := fun ⟨_, eq, t⟩ => eq.trans (congrArg CallTarget.declaration t.1)
  make _ t p fs := t = .declaration `Array.getInternal ∧
    p = [.call (.declaration trustedGetOwned.name)] ∧ fs = [trustedGetOwned]
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by rintro m n ⟨_, eq, h, _⟩; cases eq; subst h; rintro ⟨s, hEq⟩; cases hEq
  ordinary := by
    rintro m n d attr ⟨_, eq, _, d', attr', _, _, _, _, found', ext', ok, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases ext'.symm.trans ext
    exact ok
  free := by
    rintro _ _ _ _ ⟨_, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact trustedGetOwned_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact getInternal_served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact getInternal_served.related p t }
  installed := getInternalInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, typed⟩ := covered
    have hNm : nm = `Array.getInternal := typed.1
    subst hNm
    have key : row.key = .external `Array.getInternal := by
      have eq' : targetOf art.source row = .declaration `Array.getInternal := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    rw [eq] at made
    obtain ⟨_, call, rfl⟩ := made
    obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    refine mode.lift at_ hostAt ?_
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨_, there, move⟩ := moved trustedGetOwned (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move trustedGetOwned_invariants.still) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    obtain ⟨inc, hIncIdx⟩ := callIndex_of_same_contains
      (callee := ResidentReferenceCount.incrementOnceName) same adapt (by decide +kernel)
    obtain ⟨incK, incFn, incAt, incMem, incNameEq, incAdapt, incFunc⟩ :=
      decoded_func_of_callIndex site.bytes hIncIdx
    have hIncKept : Kept art.linked.functions [incrementOnceFunction] :=
      compiled_incrementOnce_ships site.compiled
    obtain ⟨incK', incMem', incSame'⟩ := hIncKept incrementOnceFunction (by simp) ⟨incK, incMem, incNameEq⟩
    obtain ⟨_, incAt', incSame⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed incMem'
      incSame' hIncIdx
    cases Option.some.inj (incAt.symm.trans incAt')
    obtain ⟨_, dDecl, attr, a, arr, idxP, prf, found, ext, core, ps, _, _, hIdx, _, ret⟩ := typed
    have hOp : RetainingHelperOperation (seen art hosted) hosted
        (largeLiveTarget mod tables (arrayHost mod)) `Array.getInternal l trustedGetOwned := by
      refine getInternalOwned_helper_operation ?_ ?_
      · intro d' found'
        cases Option.some.inj (found.symm.trans found')
        simp [ps, paramType, hIdx]
      · show hosted.symbolic.imports.all getInternalOwnedImport = true
        rw [site.imports.same]
        refine getInternalOwnedImport_of_source site.program.accepted site.compiled fun d' attr' found' ext' => ?_
        cases Option.some.inj (found.symm.trans found')
        cases ext.symm.trans ext'
        exact ⟨core, ret⟩
    exact retarget_retaining (arrayRead_agrees_largeLive (by rfl)) hOp
      site.bytes rfl site.resolved row orig at_ key same adapt func
      hIncIdx incSame incAdapt incFunc site.frontier store.retaining

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn`** for owned
`Array.getInternal` (RC-retaining via `fir_inc_once`, ZERO extra premises). -/
noncomputable def getInternalEntry : HelperEntry tablePrimitives tableHostIn :=
  getInternalEntryHost.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun _ _ ⟨_, eq, t⟩ _ _ _ => by cases eq; exact .inl (by rw [t.1]; rfl))

/-! ## Section 4: Combined entry for `Array.{getInternalBorrowed, getInternal}` -/

/-- **Combined unconditional `HelperEntry tablePrimitives tableHostIn`** uniting
`Array.getInternalBorrowed` and owned RC-retaining `Array.getInternal`
(ZERO extra premises). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  getInternalBorrowedEntry.union getInternalEntry (by
    intro t h1 h2
    change t = .declaration `Array.getInternalBorrowed at h1
    change t = .declaration `Array.getInternal at h2
    exact absurd (CallTarget.declaration.inj (h1.symm.trans h2)) (by decide))

end FirTalos.Linking.Joint.ArrayGetInternal
