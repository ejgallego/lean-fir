import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ReadWriteOpsPlaced
import FirTalos.Binary.LinkerStart

/-!
# Core resident helpers stay as they are installed

Extends `FirTalos.Binary.HelperStays` from release helpers to ALL remaining proved
core resident helper families:

1. **Read helpers:**
   - `ResidentRuntime.getTagFunction` (step `.getTag`)
   - `ResidentRuntime.isSharedFunction` (step `.isShared`)
   - `ResidentRuntime.objectProjectionFunction` and
     `ResidentRuntime.scalarProjectionFunction` (step `.readProjections`)
   - `ResidentScalarBox.unboxUInt8Function`, `unboxUInt16Function`,
     `unboxUInt32Function`, `unboxUInt64Function`, `unboxUSizeFunction`
     (step `.scalarBoxesAvailable`)
   - `ResidentFloat.float32UnboxFunction`, `unboxFunction`,
     `scalarProjectionFunction` (step `.floatAvailable`)
2. **Write & RC helpers:**
   - `ResidentMutation.setterFunction` (`objectSet` / `scalarSet`, step `.setters`)
   - `ResidentMutation.tagSetterFunction` (`setTag`, step `.tagSetters`)
   - `ResidentReferenceCount.incrementFunction` and `incrementOnceFunction`
     (step `.increments`)
3. **Allocating helpers & allocator:**
   - `ResidentAllocator.allocateFunction` (step `.allocator`, paired with `HeapStart`)
   - `ResidentConstructor.constructorFunction` (immediate & heap, step `.constructors`)
   - `ResidentClosureAllocation.partialApplicationFunction` (step `.partialApplications`)
   - `ResidentScalarBox.boxUInt8Function`, `boxUInt16Function`,
     `boxUInt16TaggedFunction`, `boxUInt32Function`, `boxUInt64Function`,
     `boxUInt64ObjectFunction`, `boxUSizeFunction` (step `.scalarBoxesAvailable`)
   - `ResidentFloat.float32BoxFunction`, `boxFunction` (step `.floatAvailable`)
   - `ResidentLiteral.literalFunction` (immediate nat & big nat at
     `.immediateNaturals`, UTF-8 string at `.stringLiterals`)

Every helper in these families satisfies:
- `Settled f` (helper name `≠ rewindName`, calls only `ResidentAllocator.allocateName`
  or nothing, no direct self-tail call),
- `Still f.body` (`regl ρ f.body = f.body` for every global remapping `ρ`),
- `Free f.name` (untouched by `ResidentPanicReport.installBounds` and `reserveRange`),
- `isHelper f.name = true` and `f.body ≠ []`.

Consequently, through `applyStepsPlanned`, `ResidentDeadCode.pruneToExports`,
`ResidentPanicReport.installBounds`, and `ResidentPanicReport.reserveRange`, every
helper installed by any of these steps stays unchanged (up to `HelperStays.Same`) in
`art.linked.functions` whenever its name survives dead-code pruning (`Kept`), and
every core runtime operation present in `art.source.runtimeOperations` reaches its
owning step and ships its exact generated helper in `art.linked.functions`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.CoreHelperStays

open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (HeapStart compiled_heapStart bind_ok regl reglOne place prune_shape
  Free installBounds_keeps reserveRange_keeps installBounds_names reserveRange_names)

open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall
open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open private applyStep from Fir.Wasm.Emit.ResidentLinker

/-! ## 1. `PureCoreHelper`, `CoreHelper`, name lemmas, and structural helpers -/

/-- A non-allocating core resident helper: makes no calls at all, touches no globals
(`Still`), is untouched by panic-report bounds/rewinding (`Free`), has a helper name,
and has a non-empty body. -/
structure PureCoreHelper (f : Function) : Prop where
  calls : Calls (fun _ => False) f.body
  still : Still f.body
  free : Free f.name
  helper : isHelper f.name = true
  nonempty : f.body ≠ []

/-- A core resident helper (allocating or non-allocating): only calls
`ResidentAllocator.allocateName` (if anything), never calls itself, touches no globals
(`Still`), is untouched by panic-report bounds/rewinding (`Free`), has a helper name,
and has a non-empty body. -/
structure CoreHelper (f : Function) : Prop where
  calls : Calls (fun n => n = ResidentAllocator.allocateName) f.body
  neAlloc : f.name ≠ ResidentAllocator.allocateName
  still : Still f.body
  free : Free f.name
  helper : isHelper f.name = true
  nonempty : f.body ≠ []

theorem PureCoreHelper.toCoreHelper {f : Function} (h : PureCoreHelper f)
    (hNe : f.name ≠ ResidentAllocator.allocateName) : CoreHelper f where
  calls := Calls.imp (fun _ => False.elim) _ h.calls
  neAlloc := hNe
  still := h.still
  free := h.free
  helper := h.helper
  nonempty := h.nonempty

mutual
private theorem noSelfTail_of_callsNe {f : Function} :
    ∀ p : List Instruction, Calls (fun n => n ≠ f.name) p →
      containsDirectSelfTailCall f p = false
  | p, h => by
    rw [containsDirectSelfTailCall.eq_def]
    split
    · next callee =>
      rw [Calls, CallsOne] at h
      exact beq_false_of_ne h.1
    · next callee _ _ =>
      rw [Calls, CallsOne] at h
      simp [beq_false_of_ne h.1]
    · next i rest _ _ =>
      rw [Calls] at h
      rw [noSelfTailOne_of_callsNe i h.1, noSelfTail_of_callsNe rest h.2]
      rfl
    · rfl
termination_by p => sizeOf p

private theorem noSelfTailOne_of_callsNe {f : Function} :
    ∀ i : Instruction, CallsOne (fun n => n ≠ f.name) i →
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

theorem isHelper_allocateName : isHelper ResidentAllocator.allocateName = true := by
  show isHelper `fir_heap_alloc = true; decide +kernel

theorem PureCoreHelper.settled {f : Function} (h : PureCoreHelper f) : Settled f where
  name := h.free.1
  calls := Calls.imp (fun _ => False.elim) _ h.calls
  tail := noSelfTail_of_callsNe f.body (Calls.imp (fun _ => False.elim) _ h.calls)

theorem PureCoreHelper.group {f : Function} (h : PureCoreHelper f) : Group [f] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact ⟨h.settled, Calls.imp (fun _ => False.elim) _ h.calls⟩

theorem PureCoreHelper.group_list {fs : List Function} (h : ∀ f ∈ fs, PureCoreHelper f) :
    Group fs := fun f hf =>
  ⟨(h f hf).settled, Calls.imp (fun _ => False.elim) _ (h f hf).calls⟩

theorem CoreHelper.settled {f : Function} (h : CoreHelper f) : Settled f where
  name := h.free.1
  calls := Calls.imp (fun _ hn => hn ▸ isHelper_allocateName) _ h.calls
  tail := noSelfTail_of_callsNe f.body (Calls.imp (fun _ hn => hn ▸ h.neAlloc.symm) _ h.calls)

private theorem silent_loop {l : FVarId} {b : List Instruction} (h : Calls (fun _ => False) b) :
    CallsOne (fun _ => False) (.loop l b) := by rw [CallsOne]; exact h

theorem allocateFunction_silent (g : Nat) :
    Calls (fun _ => False) (ResidentAllocator.allocateFunction g).body := by
  simp only [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned,
    ResidentAllocator.reuseSearchBody, ResidentAllocator.bucketAddressBody,
    ResidentAllocator.validateCandidateBody, ResidentAllocator.oomWhenTrue,
    pagesForEnd, List.cons_append, List.nil_append]
  repeat' first
    | exact silent_nil
    | refine silent_cons ?_ ?_
    | refine silent_if ?_ ?_
    | refine silent_loop ?_
    | (rw [CallsOne]; done)
    | simp [CallsOne]

theorem allocateFunction_settled (g : Nat) : Settled (ResidentAllocator.allocateFunction g) where
  name := by show ResidentAllocator.allocateName ≠ _; decide +kernel
  calls := Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)
  tail := noSelfTail_of_callsNe _ (Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g))

theorem allocateFunction_group (g : Nat) : Group [ResidentAllocator.allocateFunction g] := by
  intro f hf
  rw [List.mem_singleton.mp hf]
  exact ⟨allocateFunction_settled g, Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)⟩

theorem allocateFunction_real (g : Nat) :
    (ResidentAllocator.allocateFunction g).body ≠ [] ∧
    isHelper (ResidentAllocator.allocateFunction g).name = true :=
  ⟨by simp [ResidentAllocator.allocateFunction, trapWhenTrue], isHelper_allocateName⟩

theorem CoreHelper.group {f : Function} (h : CoreHelper f) (g : Nat) :
    Group [ResidentAllocator.allocateFunction g, f] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨allocateFunction_settled g, Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)⟩
  · refine ⟨h.settled, Calls.imp ?_ _ h.calls⟩
    intro n hn
    exact ⟨ResidentAllocator.allocateFunction g, List.mem_cons_self .., hn.symm⟩

theorem CoreHelper.group_list {fs : List Function} (h : ∀ f ∈ fs, CoreHelper f) (g : Nat) :
    Group (ResidentAllocator.allocateFunction g :: fs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hMem
  · exact ⟨allocateFunction_settled g, Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)⟩
  · refine ⟨(h x hMem).settled, Calls.imp ?_ _ (h x hMem).calls⟩
    intro n hn
    exact ⟨ResidentAllocator.allocateFunction g, List.mem_cons_self .., hn.symm⟩

/-! ### Reusable `Calls` / `Still` combinators and name helper -/

private theorem Calls.flatMap {P : Name → Prop} {α : Type} {xs : List α}
    {g : α → List Instruction} (h : ∀ x ∈ xs, Calls P (g x)) :
    Calls P (xs.flatMap g) := by
  induction xs with
  | nil => rw [List.flatMap_nil, Calls]; trivial
  | cons x xs ih =>
    rw [List.flatMap_cons, Calls.append]
    exact ⟨h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem Still.append {a b : List Instruction} (ha : Still a) (hb : Still b) :
    Still (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons i a ih =>
    intro ρ
    rw [List.cons_append, regl]
    have hHead := ha ρ
    rw [regl] at hHead
    have h1 : reglOne ρ i = i := (List.cons.inj hHead).1
    have ha' : Still a := fun ρ' => by
      have h' := ha ρ'
      rw [regl] at h'
      exact (List.cons.inj h').2
    rw [h1, ih ha' ρ]

private theorem Still.flatMap {α : Type} {xs : List α} {g : α → List Instruction}
    (h : ∀ x ∈ xs, Still (g x)) : Still (xs.flatMap g) := by
  induction xs with
  | nil => exact Still.nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact Still.append (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem calls_alloc_nil : Calls (fun n => n = ResidentAllocator.allocateName) [] := by
  rw [Calls]; trivial

private theorem calls_alloc_cons {i : Instruction} {p : List Instruction}
    (h1 : CallsOne (fun n => n = ResidentAllocator.allocateName) i)
    (h2 : Calls (fun n => n = ResidentAllocator.allocateName) p) :
    Calls (fun n => n = ResidentAllocator.allocateName) (i :: p) := by
  rw [Calls]; exact ⟨h1, h2⟩

private theorem calls_alloc_if {a b : List Instruction}
    (ha : Calls (fun n => n = ResidentAllocator.allocateName) a)
    (hb : Calls (fun n => n = ResidentAllocator.allocateName) b) :
    CallsOne (fun n => n = ResidentAllocator.allocateName) (.ifElse a b) := by
  rw [CallsOne]; exact ⟨ha, hb⟩

local macro "pure_calls" : tactic => `(tactic| repeat' first
  | assumption
  | exact silent_nil
  | refine Calls.append.mpr ⟨?_, ?_⟩
  | refine silent_cons ?_ ?_
  | refine silent_if ?_ ?_
  | (rw [CallsOne]; done)
  | (simp [CallsOne]; done))

local macro "alloc_calls" : tactic => `(tactic| repeat' first
  | assumption
  | exact calls_alloc_nil
  | refine Calls.append.mpr ⟨?_, ?_⟩
  | refine calls_alloc_cons ?_ ?_
  | refine calls_alloc_if ?_ ?_
  | (rw [CallsOne]; rfl)
  | (simp [CallsOne]; done))

local macro "core_still" : tactic => `(tactic| repeat' first
  | assumption
  | exact Still.nil
  | refine Still.append ?_ ?_
  | refine Still.cons ?_ ?_
  | refine Still.ifElse ?_ ?_
  | refine Still.loop ?_
  | (intro ρ; rw [reglOne] <;> simp; done))

private theorem numericExternals_fourth_char :
    ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all fun n =>
      match n with | .str .anonymous s => s.toList[4]? == some 'e' | _ => false) = true := by
  decide +kernel

private theorem arrayBounds_fourth_char :
    (ResidentArray.boundsFunctions.all fun f =>
      match f.name with | .str .anonymous s => s.toList[4]? == some 'e' | _ => false) = true := by
  decide +kernel

/-- Any simple name `pref ++ rest` starting with `"fir_"` whose 5th character (index 4) is
neither `'e'`, `'h'`, nor `'p'` automatically satisfies `isHelper`, `Free`, and
`≠ ResidentAllocator.allocateName`. -/
private theorem fir_name_facts (pref rest : String)
    (hPref : pref.toList.take 4 = "fir_".toList)
    (hChar4 : ∃ c, pref.toList[4]? = some c ∧ c ≠ 'e' ∧ c ≠ 'h' ∧ c ≠ 'p') :
    let n := Name.mkSimple (pref ++ rest)
    isHelper n = true ∧ Free n ∧ n ≠ ResidentAllocator.allocateName := by
  intro n
  have hStr : n = Name.str .anonymous (pref ++ rest) := rfl
  have hList : (pref ++ rest).toList = pref.toList ++ rest.toList := by
    simp [String.toList_append]
  obtain ⟨c, hc, hNeE, hNeH, hNeP⟩ := hChar4
  have hLen4 : 4 < pref.toList.length := (List.getElem?_eq_some_iff.mp hc).1
  have hAt4 : (pref ++ rest).toList[4]? = some c := by
    rw [hList, List.getElem?_append_left hLen4, hc]
  have hPrefix : "fir_".toList.isPrefixOf (pref ++ rest).toList = true := by
    have h4 : (pref ++ rest).toList.take 4 = "fir_".toList := by
      rw [hList, List.take_append_of_le_length (by omega), hPref]
    have hEq := List.take_append_drop 4 (pref ++ rest).toList
    rw [h4] at hEq
    rw [← hEq]
    simp [List.isPrefixOf]
  have hNotNum : !(ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains n = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hMem
    have hAll := Array.all_eq_true_iff_forall_mem.mp numericExternals_fourth_char n (by simpa using hMem)
    rw [hStr] at hAll
    dsimp only at hAll
    have hE : (pref ++ rest).toList[4]? = some 'e' := beq_iff_eq.mp hAll
    rw [hAt4] at hE
    exact hNeE (Option.some.inj hE)
  have hNeRewind : n ≠ ResidentAllocator.rewindName := by
    intro hEq
    have hs : pref ++ rest = "fir_heap_rewind" := by injection hEq
    have hH : (pref ++ rest).toList[4]? = some 'h' := by rw [hs]; rfl
    rw [hAt4] at hH
    exact hNeH (Option.some.inj hH)
  have hNeAlloc : n ≠ ResidentAllocator.allocateName := by
    intro hEq
    have hs : pref ++ rest = "fir_heap_alloc" := by injection hEq
    have hH : (pref ++ rest).toList[4]? = some 'h' := by rw [hs]; rfl
    rw [hAt4] at hH
    exact hNeH (Option.some.inj hH)
  have hNeAppend : n ≠ ResidentPanicReport.appendBoundsName := by
    intro hEq
    have hs : pref ++ rest = "fir_panic_report_append_bounds" := by injection hEq
    have hP : (pref ++ rest).toList[4]? = some 'p' := by rw [hs]; rfl
    rw [hAt4] at hP
    exact hNeP (Option.some.inj hP)
  have hNeBounds : ∀ g ∈ ResidentArray.boundsFunctions, g.name ≠ n := by
    intro g hg hEq
    have hAll := Array.all_eq_true_iff_forall_mem.mp arrayBounds_fourth_char g hg
    rw [hEq, hStr] at hAll
    dsimp only at hAll
    have hE : (pref ++ rest).toList[4]? = some 'e' := beq_iff_eq.mp hAll
    rw [hAt4] at hE
    exact hNeE (Option.some.inj hE)
  refine ⟨?_, ⟨hNeRewind, hNeAppend, hNeBounds⟩, hNeAlloc⟩
  rw [hStr, isHelper, hPrefix, Bool.true_and]
  exact hNotNum

private theorem fir_const_facts (s : String)
    (hPref : s.toList.take 4 = "fir_".toList)
    (hChar4 : ∃ c, s.toList[4]? = some c ∧ c ≠ 'e' ∧ c ≠ 'h' ∧ c ≠ 'p') :
    isHelper (.str .anonymous s) = true ∧ Free (.str .anonymous s) ∧
    Name.str .anonymous s ≠ ResidentAllocator.allocateName := by
  simpa using fir_name_facts s "" hPref hChar4

/-! ## 2. `PureCoreHelper` & `CoreHelper` proofs for all 14 core helper families -/

/-! ### 2a. Read helpers (`ResidentRuntime`) -/

section ReadHelpers
open ResidentRuntime
open private immediateBody checkedHeapBody alignedHeapBody heapKindBody promotedTagBody
  requireFlag loadFlags equalsConst setShared isSharedHeapBody isSharedAlignedHeapBody
  sharingHeaderBody refCountSharingBody objectProjectionFunction usizeProjectionFunction
  scalarProjectionFunction readProjectionFunction projectionHeapBody
  liveConstructorProjectionBody objectProjectionSuffix? scalarProjectionSuffix?
  checkedProjectionOffset
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (offset)

/-- Use the facts proved when placing the helper. In particular there is
only one proof about the code shared by object and USize word loads. -/
private theorem pureOfPlacement {f : Function}
    (placed : isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ Still f.body ∧ f.body ≠ []) : PureCoreHelper f := by
  obtain ⟨helper, free, calls, _, still, real⟩ := placed
  exact ⟨calls, still, free, helper, real⟩

theorem getTagFunction_pure : PureCoreHelper getTagFunction :=
  ⟨getTag_no_calls, getTag_still, getTag_free, getTag_helper, getTag_real⟩

theorem isSharedFunction_pure : PureCoreHelper isSharedFunction :=
  ⟨isShared_no_calls, isShared_still, isShared_free, isShared_helper, isShared_real⟩

theorem objectProjectionFunction_pure {index : Nat} {result : AbiKind} {f : Function}
    (ok : objectProjectionFunction index result = .ok f) : PureCoreHelper f :=
  pureOfPlacement (objectProj_facts ok)

theorem scalarProjectionFunction_pure {width byteOffset : Nat} {result : AbiKind} {f : Function}
    (ok : scalarProjectionFunction width byteOffset result = .ok f) : PureCoreHelper f :=
  pureOfPlacement (scalarProj_facts ok)

theorem usizeProjectionFunction_pure {index : Nat} {f : Function}
    (ok : usizeProjectionFunction index = .ok f) : PureCoreHelper f :=
  pureOfPlacement (usizeProj_facts ok)

theorem readProjectionFunction_pure {op : RuntimeOp} {f : Function}
    (ok : readProjectionFunction op = .ok f) : PureCoreHelper f := by
  cases op with
  | objectProj idx res => exact objectProjectionFunction_pure ok
  | usizeProj idx => exact usizeProjectionFunction_pure ok
  | scalarProj w off res => exact scalarProjectionFunction_pure ok
  | _ => cases ok

end ReadHelpers

/-! ### 2b. Write & RC helpers (`ResidentMutation`, `ResidentReferenceCount`) -/

section WriteAndRCHelpers
open ResidentMutation
open private objectSetFunction usizeSetFunction scalarSetFunction scalarStore scalarBytes
  rawAddressPrefix requireLiveConstructor equalsConst
  from Fir.Wasm.Emit.ResidentMutation

theorem objectSetFunction_pure {ordinal index : Nat} {field : AbiKind} {f : Function}
    (ok : objectSetFunction ordinal index field = .ok f) : PureCoreHelper f := by
  unfold objectSetFunction at ok
  obtain ⟨off, _, ok⟩ := bind_ok ok
  obtain ⟨idxW, _, ok⟩ := bind_ok ok
  cases ok
  have hNameEq : setterName ordinal = Name.mkSimple ("fir_setter_" ++ toString ordinal) := rfl
  have ⟨hH, hF, _⟩ := fir_name_facts "fir_setter_" (toString ordinal)
    (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
  rw [← hNameEq] at hH hF
  refine ⟨?_, ?_, hF, hH, by simp [rawAddressPrefix]⟩
  · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
      List.cons_append, List.nil_append]
    pure_calls
  · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
      List.cons_append, List.nil_append]
    core_still

theorem scalarSetFunction_pure {ordinal width byteOffset : Nat} {field : AbiKind} {f : Function}
    (ok : scalarSetFunction ordinal width byteOffset field = .ok f) : PureCoreHelper f := by
  unfold scalarSetFunction at ok
  cases hBytes : scalarBytes field with
  | none => rw [hBytes] at ok; cases ok
  | some bytes =>
    rw [hBytes] at ok
    obtain ⟨off, _, ok⟩ := bind_ok ok
    obtain ⟨wW, _, ok⟩ := bind_ok ok
    obtain ⟨reqW, _, ok⟩ := bind_ok ok
    obtain ⟨st, hSt, ok⟩ := bind_ok ok
    cases ok
    have hNameEq : setterName ordinal = Name.mkSimple ("fir_setter_" ++ toString ordinal) := rfl
    have ⟨hH, hF, _⟩ := fir_name_facts "fir_setter_" (toString ordinal)
      (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
    rw [← hNameEq] at hH hF
    have hStCalls : Calls (fun _ => False) st := by
      cases field <;> simp [scalarBytes] at hBytes <;>
        simp [scalarStore, pure, Except.pure] at hSt <;>
        (subst hSt; pure_calls)
    have hStStill : Still st := by
      cases field <;> simp [scalarBytes] at hBytes <;>
        simp [scalarStore, pure, Except.pure] at hSt <;>
        (subst hSt; core_still)
    refine ⟨?_, ?_, hF, hH, by simp [rawAddressPrefix]⟩
    · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
        List.cons_append, List.nil_append]
      pure_calls
    · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
        List.cons_append, List.nil_append]
      core_still

theorem usizeSetFunction_pure {ordinal index : Nat} {f : Function}
    (ok : usizeSetFunction ordinal index = .ok f) : PureCoreHelper f := by
  unfold usizeSetFunction at ok
  obtain ⟨off, _, ok⟩ := bind_ok ok
  obtain ⟨idxW, _, ok⟩ := bind_ok ok
  cases ok
  have hNameEq : setterName ordinal = Name.mkSimple ("fir_setter_" ++ toString ordinal) := rfl
  have ⟨hH, hF, _⟩ := fir_name_facts "fir_setter_" (toString ordinal)
    (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
  rw [← hNameEq] at hH hF
  refine ⟨?_, ?_, hF, hH, by simp [rawAddressPrefix]⟩
  · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
      List.cons_append, List.nil_append]
    pure_calls
  · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
      List.cons_append, List.nil_append]
    core_still

theorem setterFunction_pure {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (ok : setterFunction ordinal op = .ok f) : PureCoreHelper f := by
  unfold setterFunction at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases op with
    | objectSet idx field => exact objectSetFunction_pure ok
    | usizeSet idx => exact usizeSetFunction_pure ok
    | scalarSet w off field => exact scalarSetFunction_pure ok
    | _ => cases ok
  · cases ok

theorem tagSetterFunction_pure {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (ok : tagSetterFunction ordinal op = .ok f) : PureCoreHelper f := by
  unfold tagSetterFunction at ok
  peel ok
  cases ok
  have hNameEq : tagSetterName ordinal = Name.mkSimple ("fir_set_tag_" ++ toString ordinal) := rfl
  have ⟨hH, hF, _⟩ := fir_name_facts "fir_set_tag_" (toString ordinal)
    (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
  rw [← hNameEq] at hH hF
  refine ⟨?_, ?_, hF, hH, by simp [rawAddressPrefix]⟩
  · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
      List.cons_append, List.nil_append]
    pure_calls
  · simp only [rawAddressPrefix, requireLiveConstructor, equalsConst,
      List.cons_append, List.nil_append]
    core_still

end WriteAndRCHelpers

section RCHelpers
open ResidentReferenceCount
open private incrementOnceFunction checkedImmediateBody incrementBody
  persistentBody liveHeapBody alignedHeapBody heapBody equalsConst
  from Fir.Wasm.Emit.ResidentReferenceCount

private theorem incrementBody_pure (amount : Nat) :
    Calls (fun _ => False) (incrementBody amount) ∧ Still (incrementBody amount) := by
  unfold incrementBody
  dsimp only
  split <;> exact ⟨by pure_calls, by core_still⟩

private theorem checkedImmediateBody_pure (check : Bool) :
    Calls (fun _ => False) (checkedImmediateBody check) ∧ Still (checkedImmediateBody check) := by
  cases check <;> exact ⟨by simp [checkedImmediateBody]; pure_calls, by simp [checkedImmediateBody]; core_still⟩

private theorem heapBody_pure (amount : Nat) (check : Bool) :
    Calls (fun _ => False) (heapBody amount check) ∧ Still (heapBody amount check) := by
  obtain ⟨hIncC, hIncS⟩ := incrementBody_pure amount
  obtain ⟨hImmC, hImmS⟩ := checkedImmediateBody_pure check
  refine ⟨?_, ?_⟩
  · simp only [heapBody, alignedHeapBody, liveHeapBody, persistentBody, equalsConst,
      List.cons_append, List.nil_append]
    pure_calls
  · simp only [heapBody, alignedHeapBody, liveHeapBody, persistentBody, equalsConst,
      List.cons_append, List.nil_append]
    core_still

theorem incrementFunction_pure {ordinal amount : Nat} {check : Bool} {f : Function}
    (ok : incrementFunction ordinal amount check = .ok f) : PureCoreHelper f := by
  cases ok
  have hNameEq : incrementName ordinal = Name.mkSimple ("fir_inc_" ++ toString ordinal) := rfl
  have ⟨hH, hF, _⟩ := fir_name_facts "fir_inc_" (toString ordinal)
    (by decide) ⟨'i', rfl, by decide, by decide, by decide⟩
  rw [← hNameEq] at hH hF
  obtain ⟨hImmC, hImmS⟩ := checkedImmediateBody_pure check
  obtain ⟨hHeapC, hHeapS⟩ := heapBody_pure amount check
  exact ⟨by pure_calls, by core_still, hF, hH, by simp⟩

theorem incrementOnceFunction_pure : PureCoreHelper incrementOnceFunction := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_inc_once" (by decide) ⟨'i', rfl, by decide, by decide, by decide⟩
  obtain ⟨hImmC, hImmS⟩ := checkedImmediateBody_pure true
  obtain ⟨hHeapC, hHeapS⟩ := heapBody_pure 1 true
  exact ⟨by simp only [incrementOnceFunction]; pure_calls,
    by simp only [incrementOnceFunction]; core_still, hF, hH, by simp [incrementOnceFunction]⟩

end RCHelpers

/-! ### 2c. Constructor & partial-application helpers -/

section ConstructorHelpers
open ResidentConstructor
open private zeroUnwrittenBytes headerStores fieldStores store32 typedAddressResult
  from Fir.Wasm.Emit.ResidentConstructor

theorem constructorFunction_core {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (ok : constructorFunction ordinal op = .ok f) : CoreHelper f := by
  have hNameEq : constructorName ordinal = Name.mkSimple ("fir_alloc_ctor_" ++ toString ordinal) := rfl
  have ⟨hH, hF, hNeA⟩ := fir_name_facts "fir_alloc_ctor_" (toString ordinal)
    (by decide) ⟨'a', rfl, by decide, by decide, by decide⟩
  rw [← hNameEq] at hH hF hNeA
  cases op with
  | allocCtor info fields result =>
    unfold constructorFunction at ok
    dsimp only at ok
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    split at ok
    · split at ok
      · split at ok
        · obtain ⟨enc, _, ok⟩ := bind_ok ok
          cases ok
          exact ⟨by alloc_calls, hNeA, by core_still, hF, hH, by simp⟩
        · cases ok
      · obtain ⟨allocB, _, ok⟩ := bind_ok ok
        obtain ⟨_, _, ok⟩ := bind_ok ok
        obtain ⟨_, _, ok⟩ := bind_ok ok
        obtain ⟨_, _, ok⟩ := bind_ok ok
        obtain ⟨_, _, ok⟩ := bind_ok ok
        cases ok
        have hZeroC : Calls (fun n => n = ResidentAllocator.allocateName)
            (zeroUnwrittenBytes (Fir.Wasm.Concrete.ConstructorLayout.ofInfo info)) := by
          unfold zeroUnwrittenBytes
          exact Calls.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; alloc_calls
        have hZeroS : Still (zeroUnwrittenBytes (Fir.Wasm.Concrete.ConstructorLayout.ofInfo info)) := by
          unfold zeroUnwrittenBytes
          exact Still.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; core_still
        have hFieldC : Calls (fun n => n = ResidentAllocator.allocateName) (fieldStores fields) := by
          unfold fieldStores
          exact Calls.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; alloc_calls
        have hFieldS : Still (fieldStores fields) := by
          unfold fieldStores
          exact Still.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; core_still
        refine ⟨?_, hNeA, ?_, hF, hH, by simp⟩
        · simp only [headerStores, store32, typedAddressResult, List.cons_append, List.nil_append]
          alloc_calls
        · simp only [headerStores, store32, typedAddressResult, List.cons_append, List.nil_append]
          core_still
    · cases ok
  | _ => unfold constructorFunction at ok; cases ok

end ConstructorHelpers

section PartialApplyHelpers
open ResidentClosureAllocation
open private partialApplicationFunctionForKey store32
  from Fir.Wasm.Emit.ResidentClosureAllocation

theorem partialApplicationFunction_core
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {ordinal : Nat}
    {fields : Array AbiKind} {result : AbiKind} {f : Function}
    (ok : partialApplicationFunction descriptorIndices ordinal fields result = .ok f) :
    CoreHelper f := by
  have hNameEq : partialApplicationName ordinal =
      Name.mkSimple ("fir_alloc_closure_" ++ toString ordinal) := rfl
  have ⟨hH, hF, hNeA⟩ := fir_name_facts "fir_alloc_closure_" (toString ordinal)
    (by decide) ⟨'a', rfl, by decide, by decide, by decide⟩
  rw [← hNameEq] at hH hF hNeA
  unfold partialApplicationFunction partialApplicationFunctionForKey at ok
  dsimp only at ok
  split at ok
  · cases hDesc : descriptorIndices.get? fields with
    | none => rw [hDesc] at ok; cases ok
    | some descIdx =>
      rw [hDesc] at ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨allocB, _, ok⟩ := bind_ok ok
      obtain ⟨stores, hStores, ok⟩ := bind_ok ok
      cases ok
      have hZeroC : Calls (fun n => n = ResidentAllocator.allocateName)
          (ResidentClosureAllocation.zeroUnwrittenBytes fields) := by
        unfold ResidentClosureAllocation.zeroUnwrittenBytes
        refine Calls.flatMap fun p _ => ?_
        rcases p with ⟨kind, index⟩
        cases kind <;> simp only [AbiKind.valueType, store32, List.cons_append, List.nil_append] <;> alloc_calls
      have hZeroS : Still (ResidentClosureAllocation.zeroUnwrittenBytes fields) := by
        unfold ResidentClosureAllocation.zeroUnwrittenBytes
        refine Still.flatMap fun p _ => ?_
        rcases p with ⟨kind, index⟩
        cases kind <;> simp only [AbiKind.valueType, store32, List.cons_append, List.nil_append] <;> core_still
      have hStoreEach : ∀ (xs : List (AbiKind × Nat)) (ss : List (List Instruction)),
          xs.mapM (fun (kind, index) => captureStore kind index) = .ok ss →
          Calls (fun n => n = ResidentAllocator.allocateName) ss.flatten ∧ Still ss.flatten := by
        intro xs
        induction xs with
        | nil => intro ss h; cases h; exact ⟨calls_alloc_nil, Still.nil⟩
        | cons x xs ih =>
          intro ss h
          rw [List.mapM_cons] at h
          obtain ⟨s1, hs1, h⟩ := bind_ok h
          obtain ⟨sr, hsr, h⟩ := bind_ok h
          cases h
          obtain ⟨hrc, hrs⟩ := ih sr hsr
          rcases x with ⟨kind, index⟩
          dsimp only at hs1
          rw [captureStore_eq] at hs1
          cases hs1
          refine ⟨Calls.append.mpr ⟨?_, hrc⟩, Still.append ?_ hrs⟩
          · cases kind.valueType <;> alloc_calls
          · cases kind.valueType <;> core_still
      unfold captureStores at hStores
      obtain ⟨ss, hss, hFlat⟩ := bind_ok hStores
      cases hFlat
      obtain ⟨hSC, hSS⟩ := hStoreEach _ ss hss
      refine ⟨?_, hNeA, ?_, hF, hH, by simp⟩
      · simp only [ResidentClosureAllocation.headerStores, store32,
          ResidentClosureAllocation.typedAddressResult, List.cons_append, List.nil_append]
        alloc_calls
      · simp only [ResidentClosureAllocation.headerStores, store32,
          ResidentClosureAllocation.typedAddressResult, List.cons_append, List.nil_append]
        core_still
  · cases ok

end PartialApplyHelpers

/-! ### 2d. Scalar box/unbox helpers (`ResidentScalarBox`) & Float box/unbox/proj (`ResidentFloat`) -/

section BoxUnboxHelpers
open ResidentScalarBox
open private returnRetypedUInt8Raw retypeRaw trapUnless equalsConst
  requireHeapAddress requireHeaderWord heapUInt32Body heapUInt32BoxBody
  heapUInt64BoxBody heapUInt64Body heapUSizeBoxBody heapUSizeBody
  storeAddress32 storeAddress64 runtimeFunction runtimeName?
  from Fir.Wasm.Emit.ResidentScalarBox

theorem boxUInt8Function_pure : PureCoreHelper boxUInt8Function := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_box_uint8" (by decide) ⟨'b', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [boxUInt8Function, returnRetypedUInt8Raw, List.cons_append, List.nil_append]; pure_calls,
    by simp only [boxUInt8Function, returnRetypedUInt8Raw, List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [boxUInt8Function]⟩

theorem boxUInt16Function_pure : PureCoreHelper boxUInt16Function := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_box_uint16" (by decide) ⟨'b', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [boxUInt16Function, retypeRaw, List.cons_append, List.nil_append]; pure_calls,
    by simp only [boxUInt16Function, retypeRaw, List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [boxUInt16Function]⟩

theorem boxUInt16TaggedFunction_pure : PureCoreHelper boxUInt16TaggedFunction := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_box_uint16_tagged" (by decide) ⟨'b', rfl, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, hF, hH, ?_⟩
  · rw [boxUInt16TaggedFunction_body]; pure_calls
  · rw [boxUInt16TaggedFunction_body]; core_still
  · rw [boxUInt16TaggedFunction_body]; simp

theorem boxUInt32Function_core : CoreHelper boxUInt32Function := by
  have ⟨hH, hF, hNeA⟩ := fir_const_facts "fir_box_uint32" (by decide) ⟨'b', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [boxUInt32Function, heapUInt32BoxBody, storeAddress32, retypeRaw,
      List.cons_append, List.nil_append]; alloc_calls,
    hNeA,
    by simp only [boxUInt32Function, heapUInt32BoxBody, storeAddress32, retypeRaw,
      List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [boxUInt32Function, heapUInt32BoxBody]⟩

theorem boxUInt64Function_core : CoreHelper boxUInt64Function := by
  have ⟨hH, hF, hNeA⟩ := fir_const_facts "fir_box_uint64" (by decide) ⟨'b', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [boxUInt64Function, heapUInt64BoxBody, storeAddress32, storeAddress64, retypeRaw,
      List.cons_append, List.nil_append]; alloc_calls,
    hNeA,
    by simp only [boxUInt64Function, heapUInt64BoxBody, storeAddress32, storeAddress64, retypeRaw,
      List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [boxUInt64Function, heapUInt64BoxBody]⟩

theorem boxUInt64ObjectFunction_core : CoreHelper boxUInt64ObjectFunction := by
  have ⟨hH, hF, hNeA⟩ := fir_const_facts "fir_box_uint64_object" (by decide) ⟨'b', rfl, by decide, by decide, by decide⟩
  refine ⟨?_, hNeA, ?_, hF, hH, ?_⟩
  · rw [boxUInt64ObjectFunction_body]; alloc_calls
  · rw [boxUInt64ObjectFunction_body]; core_still
  · rw [boxUInt64ObjectFunction_body]; simp

theorem boxUSizeFunction_core : CoreHelper boxUSizeFunction := by
  have ⟨hH, hF, hNeA⟩ := fir_const_facts "fir_box_usize" (by decide) ⟨'b', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [boxUSizeFunction, heapUSizeBoxBody, storeAddress32, retypeRaw,
      List.cons_append, List.nil_append]; alloc_calls,
    hNeA,
    by simp only [boxUSizeFunction, heapUSizeBoxBody, storeAddress32, retypeRaw,
      List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [boxUSizeFunction, heapUSizeBoxBody]⟩

theorem unboxUInt8Function_pure : PureCoreHelper unboxUInt8Function := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_unbox_uint8" (by decide) ⟨'u', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [unboxUInt8Function, trapUnless, equalsConst, returnRetypedUInt8Raw,
      List.cons_append, List.nil_append]; pure_calls,
    by simp only [unboxUInt8Function, trapUnless, equalsConst, returnRetypedUInt8Raw,
      List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [unboxUInt8Function, trapUnless]⟩

theorem unboxUInt16Function_pure : PureCoreHelper unboxUInt16Function := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_unbox_uint16" (by decide) ⟨'u', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [unboxUInt16Function, trapUnless, equalsConst, retypeRaw,
      List.cons_append, List.nil_append]; pure_calls,
    by simp only [unboxUInt16Function, trapUnless, equalsConst, retypeRaw,
      List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [unboxUInt16Function, trapUnless]⟩

theorem unboxUInt32Function_pure : PureCoreHelper unboxUInt32Function := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_unbox_uint32" (by decide) ⟨'u', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [unboxUInt32Function, requireHeapAddress, requireHeaderWord, heapUInt32Body,
      trapUnless, equalsConst, List.cons_append, List.nil_append]; pure_calls,
    by simp only [unboxUInt32Function, requireHeapAddress, requireHeaderWord, heapUInt32Body,
      trapUnless, equalsConst, List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [unboxUInt32Function, requireHeapAddress, trapUnless]⟩

theorem unboxUInt64Function_pure : PureCoreHelper unboxUInt64Function := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_unbox_uint64" (by decide) ⟨'u', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [unboxUInt64Function, requireHeapAddress, requireHeaderWord, heapUInt64Body,
      trapUnless, equalsConst, List.cons_append, List.nil_append]; pure_calls,
    by simp only [unboxUInt64Function, requireHeapAddress, requireHeaderWord, heapUInt64Body,
      trapUnless, equalsConst, List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [unboxUInt64Function, requireHeapAddress, trapUnless]⟩

theorem unboxUSizeFunction_pure : PureCoreHelper unboxUSizeFunction := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_unbox_usize" (by decide) ⟨'u', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [unboxUSizeFunction, requireHeapAddress, requireHeaderWord, heapUSizeBody,
      trapUnless, equalsConst, List.cons_append, List.nil_append]; pure_calls,
    by simp only [unboxUSizeFunction, requireHeapAddress, requireHeaderWord, heapUSizeBody,
      trapUnless, equalsConst, List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [unboxUSizeFunction, requireHeapAddress, trapUnless]⟩

theorem scalarBox_runtimeFunction_core {op : RuntimeOp} {f : Function}
    (ok : runtimeFunction op = .ok f) : CoreHelper f := by
  unfold runtimeFunction at ok
  split at ok <;> cases ok
  · exact boxUInt8Function_pure.toCoreHelper (by decide)
  · exact boxUInt16Function_pure.toCoreHelper (by decide)
  · exact boxUInt16TaggedFunction_pure.toCoreHelper (by decide)
  · exact boxUInt32Function_core
  · exact boxUInt64Function_core
  · exact boxUInt64ObjectFunction_core
  · exact boxUSizeFunction_core
  · exact unboxUInt8Function_pure.toCoreHelper (by decide)
  · exact unboxUInt16Function_pure.toCoreHelper (by decide)
  · exact unboxUInt32Function_pure.toCoreHelper (by decide)
  · exact unboxUInt64Function_pure.toCoreHelper (by decide)
  · exact unboxUSizeFunction_pure.toCoreHelper (by decide)

end BoxUnboxHelpers

section FloatBoxHelpers
open private zeroAllocation store32 retypeAddress requireFloatingBoxHeader
  requireHeader requireHeaderWord requireHeapAddress equalsConst
  runtimeFunction runtimeName?
  from Fir.Wasm.Emit.ResidentFloat

theorem floatBoxFunction_core : CoreHelper ResidentFloat.boxFunction := by
  have ⟨hH, hF, hNeA⟩ := fir_const_facts "fir_float_box" (by decide) ⟨'f', rfl, by decide, by decide, by decide⟩
  have hZeroC : Calls (fun n => n = ResidentAllocator.allocateName)
      (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.boxedPayloadBytes))) := by
    unfold zeroAllocation
    exact Calls.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; alloc_calls
  have hZeroS : Still (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.boxedPayloadBytes))) := by
    unfold zeroAllocation
    exact Still.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; core_still
  refine ⟨?_, hNeA, ?_, hF, hH, by simp [ResidentFloat.boxFunction]⟩
  · simp only [ResidentFloat.boxFunction, store32, retypeAddress, List.cons_append, List.nil_append]
    alloc_calls
  · simp only [ResidentFloat.boxFunction, store32, retypeAddress, List.cons_append, List.nil_append]
    core_still

theorem float32BoxFunction_core : CoreHelper ResidentFloat.float32BoxFunction := by
  have ⟨hH, hF, hNeA⟩ := fir_const_facts "fir_float32_box" (by decide) ⟨'f', rfl, by decide, by decide, by decide⟩
  have hZeroC : Calls (fun n => n = ResidentAllocator.allocateName)
      (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.boxedPayloadBytes))) := by
    unfold zeroAllocation
    exact Calls.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; alloc_calls
  have hZeroS : Still (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.boxedPayloadBytes))) := by
    unfold zeroAllocation
    exact Still.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; core_still
  refine ⟨?_, hNeA, ?_, hF, hH, by simp [ResidentFloat.float32BoxFunction]⟩
  · simp only [ResidentFloat.float32BoxFunction, store32, retypeAddress, List.cons_append, List.nil_append]
    alloc_calls
  · simp only [ResidentFloat.float32BoxFunction, store32, retypeAddress, List.cons_append, List.nil_append]
    core_still

theorem floatUnboxFunction_pure : PureCoreHelper ResidentFloat.unboxFunction := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_float_unbox" (by decide) ⟨'f', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [ResidentFloat.unboxFunction, requireFloatingBoxHeader, requireHeader,
      requireHeaderWord, requireHeapAddress, equalsConst, List.cons_append, List.nil_append]; pure_calls,
    by simp only [ResidentFloat.unboxFunction, requireFloatingBoxHeader, requireHeader,
      requireHeaderWord, requireHeapAddress, equalsConst, List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [ResidentFloat.unboxFunction, requireFloatingBoxHeader, requireHeader, requireHeapAddress]⟩

theorem float32UnboxFunction_pure : PureCoreHelper ResidentFloat.float32UnboxFunction := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_float32_unbox" (by decide) ⟨'f', rfl, by decide, by decide, by decide⟩
  exact ⟨by simp only [ResidentFloat.float32UnboxFunction, requireFloatingBoxHeader, requireHeader,
      requireHeaderWord, requireHeapAddress, equalsConst, List.cons_append, List.nil_append]; pure_calls,
    by simp only [ResidentFloat.float32UnboxFunction, requireFloatingBoxHeader, requireHeader,
      requireHeaderWord, requireHeapAddress, equalsConst, List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [ResidentFloat.float32UnboxFunction, requireFloatingBoxHeader, requireHeader, requireHeapAddress]⟩

theorem floatScalarProjectionFunction_pure {width byteOffset : Nat} {f : Function}
    (ok : ResidentFloat.scalarProjectionFunction width byteOffset = .ok f) : PureCoreHelper f := by
  exact pureOfPlacement (floatScalarProj_facts ok)

theorem float_runtimeFunction_core {op : RuntimeOp} {f : Function}
    (ok : runtimeFunction op = .ok f) : CoreHelper f := by
  unfold runtimeFunction at ok
  split at ok
  · cases ok; exact float32BoxFunction_core
  · cases ok; exact float32UnboxFunction_pure.toCoreHelper (by decide)
  · cases ok; exact floatBoxFunction_core
  · cases ok; exact floatUnboxFunction_pure.toCoreHelper (by decide)
  · next width byteOffset =>
    exact (floatScalarProjectionFunction_pure ok).toCoreHelper (by
      unfold ResidentFloat.scalarProjectionFunction at ok
      peel ok
      cases ok
      have hNameEq : ResidentFloat.scalarProjectionName width byteOffset =
          Name.mkSimple ("fir_sproj_f64_" ++ (toString width ++ "_" ++ toString byteOffset)) := by
        simp [ResidentFloat.scalarProjectionName, ResidentRuntime.scalarReadName, toString, String.append_assoc]
      have ⟨_, _, hNeA⟩ := fir_name_facts "fir_sproj_f64_" (toString width ++ "_" ++ toString byteOffset)
        (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
      rw [← hNameEq] at hNeA
      exact hNeA)
  · cases ok

end FloatBoxHelpers

/-! ### 2e. Literal helpers (`ResidentLiteral`) -/

section LiteralHelpers
open ResidentLiteral
open private naturalFunction stringFunction operationName zeroAllocation
  store32 stringHeaderStores stringByteStores retagAddress
  from Fir.Wasm.Emit.ResidentLiteral

theorem literalFunction_core {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (ok : literalFunction ordinal op = .ok f) : CoreHelper f := by
  unfold literalFunction at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases op with
    | literal lit res =>
      cases lit with
      | nat val =>
        have hNameEq : operationName ordinal (.literal (.nat val) res) =
            Name.mkSimple ("fir_nat_literal_" ++ toString ordinal) := rfl
        have ⟨hH, hF, hNeA⟩ := fir_name_facts "fir_nat_literal_" (toString ordinal)
          (by decide) ⟨'n', rfl, by decide, by decide, by decide⟩
        rw [← hNameEq] at hH hF hNeA
        unfold naturalFunction at ok
        simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
        split at ok
        · split at ok
          · obtain ⟨enc, _, ok⟩ := bind_ok ok
            cases ok
            exact ⟨by alloc_calls, hNeA, by core_still, hF, hH, by simp⟩
          · obtain ⟨lc, _, ok⟩ := bind_ok ok
            obtain ⟨ab, _, ok⟩ := bind_ok ok
            cases ok
            have hZeroC : Calls (fun n => n = ResidentAllocator.allocateName)
                (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes +
                  Fir.Wasm.Concrete.naturalLimbBytes * (Fir.Wasm.Concrete.naturalLimbs val).length))) := by
              unfold zeroAllocation
              exact Calls.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; alloc_calls
            have hZeroS : Still (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes +
                  Fir.Wasm.Concrete.naturalLimbBytes * (Fir.Wasm.Concrete.naturalLimbs val).length))) := by
              unfold zeroAllocation
              exact Still.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; core_still
            have hLimbC : Calls (fun n => n = ResidentAllocator.allocateName)
                ((Fir.Wasm.Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) => [
                  .localGet ⟨`address⟩, .i64Const .uint64 limb,
                  .i64Store .uint64 (UInt32.ofNat (Fir.Wasm.Concrete.headerBytes +
                    Fir.Wasm.Concrete.naturalLimbBytes * index))]) :=
              Calls.flatMap fun _ _ => by alloc_calls
            have hLimbS : Still
                ((Fir.Wasm.Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) => [
                  .localGet ⟨`address⟩, .i64Const .uint64 limb,
                  .i64Store .uint64 (UInt32.ofNat (Fir.Wasm.Concrete.headerBytes +
                    Fir.Wasm.Concrete.naturalLimbBytes * index))]) :=
              Still.flatMap fun _ _ => by core_still
            refine ⟨?_, hNeA, ?_, hF, hH, by simp⟩
            · simp only [store32, retagAddress, List.cons_append, List.nil_append]
              alloc_calls
            · simp only [store32, retagAddress, List.cons_append, List.nil_append]
              core_still
        · cases ok
      | str val =>
        have hNameEq : operationName ordinal (.literal (.str val) res) =
            Name.mkSimple ("fir_string_literal_" ++ toString ordinal) := rfl
        have ⟨hH, hF, hNeA⟩ := fir_name_facts "fir_string_literal_" (toString ordinal)
          (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
        rw [← hNameEq] at hH hF hNeA
        unfold stringFunction at ok
        simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
        split at ok
        · obtain ⟨bl, _, ok⟩ := bind_ok ok
          obtain ⟨ab, _, ok⟩ := bind_ok ok
          cases ok
          have hZeroC : Calls (fun n => n = ResidentAllocator.allocateName)
              (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes +
                val.toUTF8.data.toList.length))) := by
            unfold zeroAllocation
            exact Calls.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; alloc_calls
          have hZeroS : Still (zeroAllocation (Fir.Wasm.Concrete.align8 (Fir.Wasm.Concrete.headerBytes +
                val.toUTF8.data.toList.length))) := by
            unfold zeroAllocation
            exact Still.flatMap fun _ _ => by simp only [store32, List.cons_append, List.nil_append]; core_still
          have hBytesC : Calls (fun n => n = ResidentAllocator.allocateName)
              (stringByteStores val.toUTF8.data.toList) := by
            unfold stringByteStores
            exact Calls.flatMap fun _ _ => by alloc_calls
          have hBytesS : Still (stringByteStores val.toUTF8.data.toList) := by
            unfold stringByteStores
            exact Still.flatMap fun _ _ => by core_still
          refine ⟨?_, hNeA, ?_, hF, hH, by simp⟩
          · simp only [stringHeaderStores, store32, retagAddress, List.cons_append, List.nil_append]
            alloc_calls
          · simp only [stringHeaderStores, store32, retagAddress, List.cons_append, List.nil_append]
            core_still
        · cases ok
      | _ => cases ok
    | _ => cases ok
  · cases ok

end LiteralHelpers

/-! ## 3. Generic preservation engine (`pruneToExports`, `installBounds`/`reserveRange`, `applyStepsPlanned`) -/

/-- Any list of `Still` helpers present before `pruneToExports` stays `Kept` after pruning. -/
theorem kept_prune_still {m out : Fir.Wasm.Module} {exports : Array Name} {fs : List Function}
    (has : Has m.functions fs) (still : ∀ f ∈ fs, Still f.body)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    Kept out.functions fs := by
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape ok
  generalize place names at_ old new _ = ρ at pruned
  intro f mem ⟨h, there, same⟩
  obtain ⟨k, in_, kept⟩ := has f mem
  have there' : h ∈ out.functions.toList := by simpa using there
  rw [pruned.functions] at there'
  obtain ⟨h', mem', rfl⟩ := List.mem_map.mp there'
  have alive := (List.mem_filter.mp mem').2
  refine ⟨{ k with body := regl ρ k.body }, ?_, kept.name, kept.params, kept.results,
    kept.locals, by rw [kept.body]; exact still f mem ρ⟩
  have : { k with body := regl ρ k.body } ∈ out.functions.toList := by
    rw [pruned.functions]
    refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using in_, ?_⟩, rfl⟩
    rw [kept.name, ← same]; exact alive
  simpa using this

/-- Any list of `Free` helpers `Kept` after `linkModule` stays `Kept` after
`ResidentPanicReport.installBounds` and `ResidentPanicReport.reserveRange`. -/
theorem kept_post_link_free {d : ResidentPanicReport.Descriptor} {l out : Fir.Wasm.Module}
    {fs : List Function} (kept : Kept l.functions fs) (free : ∀ f ∈ fs, Free f.name)
    (last : ResidentPanicReport.reserveRange d (ResidentPanicReport.installBounds d l) = .ok out) :
    Kept out.functions fs := by
  intro f mem ⟨h, at_, same⟩
  have hFree := free f mem
  have there : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, memK, eq⟩ := reserveRange_names last at_
    rcases installBounds_names memK with bad | ⟨k', memK', eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) hFree.2.1
    · exact ⟨k', memK', eq'.trans (eq.trans same)⟩
  obtain ⟨k, at_, sameK⟩ := kept f mem there
  have named : Free k.name := sameK.name ▸ hFree
  exact ⟨k, reserveRange_keeps last (installBounds_keeps _ _ at_ named) named.1, sameK⟩

/-- Allocator installation also puts `ResidentAllocator.allocateFunction g` into `out.functions`. -/
theorem allocator_has_alloc (m : Fir.Wasm.Module) :
    Post (fun out => ∃ g, ResidentAllocator.allocateFunction g ∈ out.functions)
      (ResidentAllocator.install m false) := by
  intro out ok
  unfold ResidentAllocator.install at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  peel ok
  all_goals
    cases ok
    exact ⟨m.cacheGlobalCount + m.globals.size,
      Array.mem_append_right _ (by simp [ResidentAllocator.functions])⟩

theorem alloc_step_has_alloc {m out : Fir.Wasm.Module} (ok : applyStep false .allocator m = .ok out) :
    ∃ g, ResidentAllocator.allocateFunction g ∈ out.functions := by
  unfold applyStep at ok
  exact HelperExports.transform_post (allocator_has_alloc m) _ ok

theorem has_singleton {a : Array Function} {f : Function} (h : f ∈ a) : Has a [f] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact ⟨f, h, .refl f⟩

theorem Has.sub_list {a : Array Function} {fs gs : List Function}
    (h : Has a gs) (sub : ∀ f ∈ fs, f ∈ gs) : Has a fs :=
  fun f hf => h f (sub f hf)

theorem Kept.sub_list {a : Array Function} {fs gs : List Function}
    (h : Kept a gs) (sub : ∀ f ∈ fs, f ∈ gs) : Kept a fs :=
  fun f hf => h f (sub f hf)


theorem array_mapIdxM_mem {ε α β : Type} {f : Nat → α → Except ε β}
    {xs : Array α} {ys : Array β} (ok : xs.mapIdxM f = .ok ys) :
    (∀ i x, xs[i]? = some x → ∃ y ∈ ys, f i x = .ok y) ∧
    (∀ y ∈ ys, ∃ i x, xs[i]? = some x ∧ f i x = .ok y) := by
  unfold Array.mapIdxM Array.mapFinIdxM at ok
  have hLoop : ∀ (rem j : Nat) (h : rem + j = xs.size) (acc out : Array β),
      (∀ y ∈ acc, ∃ i x, xs[i]? = some x ∧ f i x = .ok y) →
      Array.mapFinIdxM.map xs (fun i a _ => f i a) rem j h acc = .ok out →
      (∀ y ∈ acc, y ∈ out) ∧
      (∀ i x, j ≤ i → xs[i]? = some x → ∃ y ∈ out, f i x = .ok y) ∧
      (∀ y ∈ out, ∃ i x, xs[i]? = some x ∧ f i x = .ok y) := by
    intro rem
    induction rem with
    | zero =>
      intro j h acc out hAcc hOk
      unfold Array.mapFinIdxM.map at hOk; cases hOk
      refine ⟨fun _ hy => hy, fun i x hGe hAt => ?_, hAcc⟩
      have hLt : i < xs.size := by
        cases Nat.lt_or_ge i xs.size with
        | inl hl => exact hl
        | inr hg => rw [Array.getElem?_eq_none hg] at hAt; cases hAt
      omega
    | succ rem ih =>
      intro j h acc out hAcc hOk
      unfold Array.mapFinIdxM.map at hOk
      obtain ⟨y, hy, hRest⟩ := bind_ok hOk
      have hJlt : j < xs.size := by omega
      have hAcc' : ∀ z ∈ acc.push y, ∃ i x, xs[i]? = some x ∧ f i x = .ok z := by
        intro z hz
        rcases Array.mem_push.mp hz with hOld | rfl
        · exact hAcc z hOld
        · exact ⟨j, xs[j], Array.getElem?_eq_getElem hJlt, hy⟩
      obtain ⟨hMono, hFwd, hBwd⟩ := ih (j + 1) (by omega) (acc.push y) out hAcc' hRest
      refine ⟨fun z hz => hMono z (Array.mem_push_of_mem _ hz), fun i x hGe hAt => ?_, hBwd⟩
      by_cases hEq : i = j
      · subst hEq
        rw [Array.getElem?_eq_getElem hJlt, Option.some.injEq] at hAt
        subst hAt
        exact ⟨y, hMono y Array.mem_push_self, hy⟩
      · exact hFwd i x (by omega) hAt
  obtain ⟨_, hFwd, hBwd⟩ := hLoop xs.size 0 (by omega) (Array.emptyWithCapacity xs.size) ys
    (fun _ h => by simp at h) ok
  exact ⟨fun i x hAt => hFwd i x (Nat.zero_le i) hAt, hBwd⟩

/-- Allocator helper (`ResidentAllocator.allocateFunction k` + `HeapStart` + `Settled`). -/
theorem compiled_allocator_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    ∃ k, HeapStart art.linked k ∧ Settled (ResidentAllocator.allocateFunction k) := by
  obtain ⟨k, hStart⟩ := compiled_heapStart ok
  exact ⟨k, hStart, allocateFunction_settled k⟩

/-! ## 3. `CallsRuntime`, `HasOpCall`, and generic pipeline lifts -/

section PipelineInfra
open FirTalos.Binary.CompiledAbi (mapError_ok output_same)
open FirTalos.Linker (Code subst substOne subst_flatMap planCode batch_subst
  PlanResult persistentPlan planTargets probeModule)
open private validateModuleShapeWithIndex firstDuplicateIndexed? from Fir.Wasm.Validate
open private applyStep applySteps applyPersistentPlan applyStepsPlanned helperTailCalls
  isTailCallStep requiresMaterializedBodies availableCallSiteRewrites transform
  rewriteFunctionBatch rewriteProbeName rewriteProbeLabel
  from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private freshEvaluator from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (routeOne)
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport
open private rewrite operation table table_reference from Fir.Wasm.Emit.BinaryNames

private theorem transform_ok {ε : Type} [Repr ε] {label : String}
    {f : Fir.Wasm.Module → Except ε Fir.Wasm.Module} {m out : Fir.Wasm.Module}
    (ok : transform label f m = .ok out) : f m = .ok out :=
  mapError_ok ok

/-! ### 3a. `CallsRuntime`, `HasOpCall`, and `collectRuntimeOps` lemmas -/

mutual
/-- `op` is invoked by at least one `.call (.runtime op)` inside `p`. -/
def CallsRuntime (op : RuntimeOp) : List Instruction → Prop
  | [] => False
  | i :: is => CallsRuntimeOne op i ∨ CallsRuntime op is
termination_by is => sizeOf is

def CallsRuntimeOne (op : RuntimeOp) : Instruction → Prop
  | .call (.runtime cand) => cand = op
  | .block _ b => CallsRuntime op b
  | .loop _ b => CallsRuntime op b
  | .ifElse a b => CallsRuntime op a ∨ CallsRuntime op b
  | _ => False
termination_by i => sizeOf i
end

/-- `op` is in `m.runtimeOperations`, witnessed by a runtime call in a non-rewind function. -/
def HasOpCall (op : RuntimeOp) (m : Fir.Wasm.Module) : Prop :=
  op ∈ m.runtimeOperations ∧
  ∃ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName ∧ CallsRuntime op f.body

private theorem callsRuntime_append {op : RuntimeOp} {a b : List Instruction} :
    CallsRuntime op (a ++ b) ↔ CallsRuntime op a ∨ CallsRuntime op b := by
  induction a with
  | nil => simp [CallsRuntime]
  | cons i a ih => rw [List.cons_append, CallsRuntime, CallsRuntime, ih, or_assoc]

mutual
private theorem rewriter_preserves_callsRuntime {φ : Instruction → Instruction} {op : RuntimeOp}
    (w : Rewriter φ) (hKeep : φ (.call (.runtime op)) = .call (.runtime op)) :
    ∀ p : List Instruction, CallsRuntime op p → CallsRuntime op (p.map φ)
  | [], h => by rw [CallsRuntime] at h; exact h.elim
  | i :: is, h => by
    rw [CallsRuntime] at h
    rw [List.map_cons, CallsRuntime]
    rcases h with h1 | h2
    · exact .inl (rewriter_preserves_callsRuntimeOne w hKeep i h1)
    · exact .inr (rewriter_preserves_callsRuntime w hKeep is h2)
termination_by p => sizeOf p

private theorem rewriter_preserves_callsRuntimeOne {φ : Instruction → Instruction} {op : RuntimeOp}
    (w : Rewriter φ) (hKeep : φ (.call (.runtime op)) = .call (.runtime op)) :
    ∀ i : Instruction, CallsRuntimeOne op i → CallsRuntimeOne op (φ i)
  | i, h => by
    cases i
    case call t =>
      cases t with
      | declaration _ => simp only [CallsRuntimeOne] at h
      | runtime _ => simp only [CallsRuntimeOne] at h; cases h; rw [hKeep]; simp only [CallsRuntimeOne]
    case block l b => simp only [CallsRuntimeOne] at h; rw [w.block]; simp only [CallsRuntimeOne]; exact rewriter_preserves_callsRuntime w hKeep b h
    case loop l b => simp only [CallsRuntimeOne] at h; rw [w.loop]; simp only [CallsRuntimeOne]; exact rewriter_preserves_callsRuntime w hKeep b h
    case ifElse a b =>
      simp only [CallsRuntimeOne] at h; rw [w.ifElse]; simp only [CallsRuntimeOne]
      rcases h with ha | hb
      · exact .inl (rewriter_preserves_callsRuntime w hKeep a ha)
      · exact .inr (rewriter_preserves_callsRuntime w hKeep b hb)
    all_goals (simp only [CallsRuntimeOne] at h)
termination_by i => sizeOf i
end

mutual
private theorem rewriterMany_preserves_callsRuntime {ψ : List Instruction → List Instruction}
    {φ : Instruction → List Instruction} {op : RuntimeOp}
    (w : RewriterMany ψ φ) (hKeep : CallsRuntime op (φ (.call (.runtime op)))) :
    ∀ p : List Instruction, CallsRuntime op p → CallsRuntime op (ψ p)
  | [], h => by rw [CallsRuntime] at h; exact h.elim
  | i :: is, h => by
    rw [CallsRuntime] at h
    rw [w.list, List.flatMap_cons, callsRuntime_append]
    rcases h with h1 | h2
    · exact .inl (rewriterMany_preserves_callsRuntimeOne w hKeep i h1)
    · rw [← w.list]; exact .inr (rewriterMany_preserves_callsRuntime w hKeep is h2)
termination_by p => sizeOf p

private theorem rewriterMany_preserves_callsRuntimeOne {ψ : List Instruction → List Instruction}
    {φ : Instruction → List Instruction} {op : RuntimeOp}
    (w : RewriterMany ψ φ) (hKeep : CallsRuntime op (φ (.call (.runtime op)))) :
    ∀ i : Instruction, CallsRuntimeOne op i → CallsRuntime op (φ i)
  | i, h => by
    cases i
    case call t =>
      cases t with
      | declaration _ => simp only [CallsRuntimeOne] at h
      | runtime _ => simp only [CallsRuntimeOne] at h; cases h; exact hKeep
    case block l b => simp only [CallsRuntimeOne] at h; rw [w.block, CallsRuntime]; simp only [CallsRuntimeOne]; exact .inl (rewriterMany_preserves_callsRuntime w hKeep b h)
    case loop l b => simp only [CallsRuntimeOne] at h; rw [w.loop, CallsRuntime]; simp only [CallsRuntimeOne]; exact .inl (rewriterMany_preserves_callsRuntime w hKeep b h)
    case ifElse a b =>
      simp only [CallsRuntimeOne] at h; rw [w.ifElse, CallsRuntime]; simp only [CallsRuntimeOne]
      rcases h with ha | hb
      · exact .inl (.inl (rewriterMany_preserves_callsRuntime w hKeep a ha))
      · exact .inl (.inr (rewriterMany_preserves_callsRuntime w hKeep b hb))
    all_goals (simp only [CallsRuntimeOne] at h)
termination_by i => sizeOf i
end

mutual
private theorem collectInstruction_mono (op : RuntimeOp) :
    ∀ (i : Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ s.1 → op ∈ (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s i).1
  | i, s, h => by
    cases i
    case call t =>
      cases t <;> unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      · exact h
      · split <;> first | exact h | exact Array.mem_push_of_mem _ h
    case block l b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_mono op b s h
    case loop l b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_mono op b s h
    case ifElse a b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_mono op b _ (collectInstructions_mono op a s h)
    all_goals (unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact h)
termination_by i => sizeOf i

private theorem collectInstructions_mono (op : RuntimeOp) :
    ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ s.1 → op ∈ (xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s).1
  | [], _, h => h
  | i :: is, s, h => by
    rw [List.foldl_cons]
    exact collectInstructions_mono op is _ (collectInstruction_mono op i s h)
termination_by xs => sizeOf xs
end

private def CollectInv (s : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  ∀ x, s.2.contains x = true → x ∈ s.1

mutual
private theorem collectInstruction_inv :
    ∀ (i : Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectInv s → CollectInv (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s i)
  | i, s, h => by
    cases i
    case call t =>
      cases t <;> unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      · exact h
      · split
        · exact h
        · intro x hx
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true_iff.mp hx with hEq | hOld
          · rw [beq_iff_eq.mp hEq]; exact Array.mem_push_self
          · exact Array.mem_push_of_mem _ (h x hOld)
    case block l b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_inv b s h
    case loop l b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_inv b s h
    case ifElse a b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_inv b _ (collectInstructions_inv a s h)
    all_goals (unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; exact h)
termination_by i => sizeOf i

private theorem collectInstructions_inv :
    ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectInv s → CollectInv (xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s)
  | [], _, h => h
  | i :: is, s, h => by
    rw [List.foldl_cons]
    exact collectInstructions_inv is _ (collectInstruction_inv i s h)
termination_by xs => sizeOf xs
end

mutual
private theorem collectInstruction_of_callsRuntime (op : RuntimeOp) :
    ∀ (i : Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectInv s → CallsRuntimeOne op i →
      op ∈ (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s i).1
  | i, s, hInv, h => by
    cases i
    case call t =>
      cases t with
      | declaration _ => simp only [CallsRuntimeOne] at h
      | runtime cand =>
        simp only [CallsRuntimeOne] at h
        subst h
        unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
        cases hC : s.2.contains cand with
        | true => simp; exact hInv cand hC
        | false => simp
    case block l b =>
      simp only [CallsRuntimeOne] at h
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_of_callsRuntime op b s hInv h
    case loop l b =>
      simp only [CallsRuntimeOne] at h
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_of_callsRuntime op b s hInv h
    case ifElse a b =>
      simp only [CallsRuntimeOne] at h
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
      rcases h with ha | hb
      · exact collectInstructions_mono op b _ (collectInstructions_of_callsRuntime op a s hInv ha)
      · exact collectInstructions_of_callsRuntime op b _ (collectInstructions_inv a s hInv) hb
    all_goals (simp only [CallsRuntimeOne] at h)
termination_by i => sizeOf i

private theorem collectInstructions_of_callsRuntime (op : RuntimeOp) :
    ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectInv s → CallsRuntime op xs →
      op ∈ (xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s).1
  | [], _, _, h => by rw [CallsRuntime] at h; exact h.elim
  | i :: is, s, hInv, h => by
    rw [CallsRuntime] at h
    rw [List.foldl_cons]
    rcases h with h1 | h2
    · exact collectInstructions_mono op is _ (collectInstruction_of_callsRuntime op i s hInv h1)
    · exact collectInstructions_of_callsRuntime op is _ (collectInstruction_inv i s hInv) h2
termination_by xs => sizeOf xs
end

private theorem collectRuntimeOps_of_callsRuntime {op : RuntimeOp} {fs : Array Function}
    {f : Function} (hMem : f ∈ fs) (hCall : CallsRuntime op f.body) :
    op ∈ Fir.Wasm.collectRuntimeOps fs := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  have hStep : ∀ (fns : List Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      CollectInv s → (∃ g ∈ fns, CallsRuntime op g.body) →
      op ∈ (fns.foldl (fun acc fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction acc) s).1 := by
    intro fns
    induction fns with
    | nil => intro _ _ ⟨_, h, _⟩; cases h
    | cons g gs ih =>
      intro s hInv ⟨g', hg', hC⟩
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hg' with rfl | hRest
      · have hHere := collectInstructions_of_callsRuntime op g'.body s hInv hC
        have hMono : ∀ (rest : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
            op ∈ st.1 → op ∈ (rest.foldl (fun acc fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction acc) st).1 := by
          intro rest
          induction rest with
          | nil => intro _ hs; exact hs
          | cons r rs ihr => intro st hs; rw [List.foldl_cons]; exact ihr _ (collectInstructions_mono op r.body st hs)
        exact hMono gs _ hHere
      · exact ih _ (collectInstructions_inv g.body s hInv) ⟨g', hRest, hC⟩
  exact hStep fs.toList _ (fun _ h => by simp at h) ⟨f, Array.mem_toList_iff.mpr hMem, hCall⟩

mutual
private theorem callsRuntime_of_collectInstruction {op : RuntimeOp} :
    ∀ (i : Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s i).1 →
      op ∈ s.1 ∨ CallsRuntimeOne op i
  | i, s, h => by
    cases i
    case call t =>
      cases t <;> unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction at h
      · exact .inl h
      · split at h
        · exact .inl h
        · rcases Array.mem_push.mp h with hOld | hEq
          · exact .inl hOld
          · exact .inr (by simp only [CallsRuntimeOne]; exact hEq.symm)
    case block l b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction at h
      rcases callsRuntime_of_collectInstructions b s h with h1 | h2
      · exact .inl h1
      · exact .inr (by simp only [CallsRuntimeOne]; exact h2)
    case loop l b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction at h
      rcases callsRuntime_of_collectInstructions b s h with h1 | h2
      · exact .inl h1
      · exact .inr (by simp only [CallsRuntimeOne]; exact h2)
    case ifElse a b =>
      unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction at h
      rcases callsRuntime_of_collectInstructions b _ h with h1 | h2
      · rcases callsRuntime_of_collectInstructions a s h1 with h3 | h4
        · exact .inl h3
        · exact .inr (by simp only [CallsRuntimeOne]; exact .inl h4)
      · exact .inr (by simp only [CallsRuntimeOne]; exact .inr h2)
    all_goals (unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction at h; exact .inl h)
termination_by i => sizeOf i

private theorem callsRuntime_of_collectInstructions {op : RuntimeOp} :
    ∀ (xs : List Instruction) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ (xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s).1 →
      op ∈ s.1 ∨ CallsRuntime op xs
  | [], _, h => .inl h
  | i :: is, s, h => by
    rw [List.foldl_cons] at h
    rcases callsRuntime_of_collectInstructions is _ h with h1 | h2
    · rcases callsRuntime_of_collectInstruction i s h1 with h3 | h4
      · exact .inl h3
      · exact .inr (by rw [CallsRuntime]; exact .inl h4)
    · exact .inr (by rw [CallsRuntime]; exact .inr h2)
termination_by xs => sizeOf xs
end

private theorem callsRuntime_of_collectRuntimeOps {op : RuntimeOp} {fs : Array Function}
    (hMem : op ∈ Fir.Wasm.collectRuntimeOps fs) :
    ∃ f ∈ fs, CallsRuntime op f.body := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom at hMem
  dsimp only at hMem
  rw [← Array.foldl_toList] at hMem
  have hStep : ∀ (fns : List Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ (fns.foldl (fun acc fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction acc) s).1 →
      op ∈ s.1 ∨ ∃ f ∈ fns, CallsRuntime op f.body := by
    intro fns
    induction fns with
    | nil => intro _ h; exact .inl h
    | cons g gs ih =>
      intro s h
      rw [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨f, hf, hC⟩
      · rcases callsRuntime_of_collectInstructions g.body s h1 with h2 | h3
        · exact .inl h2
        · exact .inr ⟨g, List.mem_cons_self .., h3⟩
      · exact .inr ⟨f, List.mem_cons_of_mem _ hf, hC⟩
  rcases hStep fs.toList _ hMem with hEmpty | ⟨f, hf, hC⟩
  · simp at hEmpty
  · exact ⟨f, Array.mem_toList_iff.mp hf, hC⟩

private theorem collectRuntimeOpsFrom_mono {op : RuntimeOp} {init : Array RuntimeOp}
    {fs : Array Function} (h : op ∈ init) :
    op ∈ Fir.Wasm.collectRuntimeOpsFrom init fs := by
  unfold Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  have hFns : ∀ (fns : List Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
      op ∈ s.1 → op ∈ (fns.foldl (fun acc fn => fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction acc) s).1 := by
    intro fns
    induction fns with
    | nil => intro _ hs; exact hs
    | cons f rest ih => intro s hs; rw [List.foldl_cons]; exact ih _ (collectInstructions_mono op f.body s hs)
  exact hFns fs.toList _ h

private theorem updateRuntimeOps_mem {op : RuntimeOp} {ops removed : Array RuntimeOp}
    {helpers : Array Function}
    (hMem : op ∈ ops) (hNotRem : ∀ r ∈ removed, r ≠ op) :
    op ∈ Fir.Wasm.updateRuntimeOps ops removed helpers := by
  unfold Fir.Wasm.updateRuntimeOps
  dsimp only
  apply collectRuntimeOpsFrom_mono
  rw [Array.mem_filter]
  refine ⟨hMem, ?_⟩
  rw [Bool.not_eq_true', ← Array.foldl_toList]
  have hFold : ∀ (rs : List RuntimeOp) (s : Std.HashSet RuntimeOp),
      (∀ r ∈ rs, r ≠ op) → s.contains op = false →
      (rs.foldl (fun acc r => acc.insert r) s).contains op = false := by
    intro rs
    induction rs with
    | nil => intro _ _ hs; exact hs
    | cons r rest ih =>
      intro s hAll hs
      rw [List.foldl_cons]
      apply ih _ (fun r' hr' => hAll r' (List.mem_cons_of_mem _ hr'))
      simp [Std.HashSet.contains_insert, beq_false_of_ne (hAll r (List.mem_cons_self ..)), hs]
  exact hFold removed.toList _ (fun r hr => hNotRem r (by simpa using hr)) (by simp)

local macro "step_post" : tactic => `(tactic| repeat' with_reducible first
  | exact Post.throw
  | exact Post.error
  | refine Post.pure ?_
  | refine Post.ok ?_
  | refine Post.ite (fun _ => ?_) (fun _ => ?_)
  | exact Post.throwBind
  | refine Post.pureBind ?_
  | refine Post.keep fun _ _ => ?_
  | split
  | dsimp only)

private theorem post_of {ε α : Type} {x : Except ε α} {a : α} {P : α → Prop}
    (ok : x = .ok a) (h : Post P x) : P a :=
  h a ok

private theorem validateModule_runtimeOps_cover {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    (∀ op, op ∈ Fir.Wasm.collectRuntimeOps m.functions → op ∈ m.runtimeOperations) ∧
    (∀ op, op ∈ m.runtimeOperations →
      op ∈ Fir.Wasm.collectRuntimeOps m.functions ∨
      Fir.Wasm.isDeclaredInitializerCacheSet m m.checkIndex.callSignature? op = true) := by
  unfold Fir.Wasm.validateModule at hValid
  obtain ⟨_, hShape, _⟩ := bind_ok hValid
  unfold validateModuleShapeWithIndex at hShape
  dsimp only at hShape
  cases h1 : firstDuplicateIndexed? (m.functions.map (·.name)) <;> rw [h1] at hShape <;> try cases hShape
  cases h2 : firstDuplicateIndexed? m.closureDispatch <;> rw [h2] at hShape <;> try cases hShape
  cases h3 : firstDuplicateIndexed? m.closureDescriptors <;> rw [h3] at hShape <;> try cases hShape
  obtain ⟨_, _, hShape⟩ := bind_ok hShape
  cases h4 : Fir.Wasm.runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations
      (Fir.Wasm.collectRuntimeOps m.functions) with
  | true => exact (Fir.Wasm.runtimeOperationsValid_iff _ _ _ _).mp h4
  | false => rw [h4] at hShape; cases hShape

private theorem array_mapM_mem_local {ε α β : Type} {f : α → Except ε β} {xs : Array α} {ys : Array β}
    (ok : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases hL : xs.toList.mapM f with
  | error _ => rw [hL] at ok; cases ok
  | ok zs =>
    rw [hL] at ok; cases ok
    have hList : ∀ (as : List α) (bs : List β), as.mapM f = .ok bs → ∀ b ∈ bs, ∃ a ∈ as, f a = .ok b := by
      intro as
      induction as with
      | nil => intro _ ok b hb; cases ok; cases hb
      | cons a as ih =>
        intro bs ok b hb
        rw [List.mapM_cons] at ok
        obtain ⟨y, hy, ok⟩ := bind_ok ok
        obtain ⟨ys', hys', ok⟩ := bind_ok ok
        cases ok
        rcases List.mem_cons.mp hb with rfl | hRest
        · exact ⟨a, List.mem_cons_self .., hy⟩
        · obtain ⟨a', ha', hf'⟩ := ih ys' hys' b hRest
          exact ⟨a', List.mem_cons_of_mem _ ha', hf'⟩
    intro y hy
    obtain ⟨x, hx, hfx⟩ := hList xs.toList zs hL y (by simpa using hy)
    exact ⟨x, by simpa using hx, hfx⟩

private theorem mem_of_mem_zipIdx {α : Type} {xs : List α} {x : α} {i : Nat}
    (h : (x, i) ∈ xs.zipIdx) : x ∈ xs := by
  obtain ⟨_, _, hEq⟩ := List.mem_zipIdx h
  have hLt : i < xs.length := by omega
  have hGet : xs[i] = x := by simpa using hEq.symm
  rw [← hGet]
  exact List.getElem_mem hLt

private theorem list_find?_none_of_ne {op : RuntimeOp} (rs : List (RuntimeOp × Name))
    (hAll : ∀ p ∈ rs, p.1 ≠ op) : rs.find? (·.1 == op) = none := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    simp only [List.find?, beq_false_of_ne (hAll p (List.mem_cons_self ..))]
    exact ih fun q hq => hAll q (List.mem_cons_of_mem _ hq)

private theorem list_lookup_none_of_ne {op : RuntimeOp} (rs : List (RuntimeOp × Name))
    (hAll : ∀ p ∈ rs, p.1 ≠ op) : rs.lookup op = none := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    simp [List.lookup, beq_false_of_ne (hAll p (List.mem_cons_self ..)).symm,
      ih fun q hq => hAll q (List.mem_cons_of_mem _ hq)]

/-! ### 3b. Generic pipeline lift for `PureCoreHelper` and `CoreHelper` steps -/

/-- Step-level installer contract for a non-allocating (`PureCoreHelper`) family. -/
structure PureStepSpec (target : ResidentLinker.Step)
    (P : Fir.Wasm.Module → List Function → Prop) : Prop where
  notTail : isTailCallStep target = false
  notMat : requiresMaterializedBodies target = false
  install : ∀ m out, applyStep false target m = .ok out →
    ∃ fs, P m fs ∧ Has out.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f

/-- Step-level installer contract for an allocating (`CoreHelper`) family running after `.allocator`. -/
structure CoreStepSpec (target : ResidentLinker.Step)
    (P : Fir.Wasm.Module → List Function → Prop) : Prop where
  notTail : isTailCallStep target = false
  notMat : requiresMaterializedBodies target = false
  install : ∀ m out, applyStep false target m = .ok out →
    ∃ fs, P m fs ∧ Has out.functions fs ∧ ∀ f ∈ fs, CoreHelper f

/-- Lift a `PureStepSpec` through `applySteps`. -/
theorem steps_pure_ships {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop}
    (spec : PureStepSpec target P) :
    ∀ (xs : List ResidentLinker.Step) (m p : Fir.Wasm.Module),
      target ∈ xs → applySteps false xs m = .ok p →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        P m_t fs ∧ Has p.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f
  | [], _, _, mem, _ => nomatch mem
  | s :: xs, m, p, mem, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    by_cases here : s = target
    · subst here
      obtain ⟨fs, hP, hHas, hPure⟩ := spec.install m a first
      exact ⟨m, fs, rfl, hP, hHas.stay (PureCoreHelper.group_list hPure) (steps xs a p run), hPure⟩
    · have mem' : target ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm here)
      obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ := steps_pure_ships spec xs a p mem' run
      exact ⟨m_t, fs, hTab.trans (ClosureTables.step s m a first), hP, hHas, hPure⟩

/-- Lift a `PureStepSpec` through `applyPersistentPlan`. -/
theorem plan_pure_ships {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop}
    (spec : PureStepSpec target P) {xs : Array ResidentLinker.Step}
    {m n : Fir.Wasm.Module} (mem : target ∈ xs.toList)
    (ok : applyPersistentPlan xs m = .ok n) :
    ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
      P m_t fs ∧ Has n.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f := by
  rcases persistentPlan xs m n ok with ⟨none, _⟩ | ⟨p, plan, r⟩
  · have : xs.toList = [] := by simpa using none
    rw [this] at mem; cases mem
  · obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ := steps_pure_ships spec xs.toList (probeModule m) p mem r.steps
    have hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true :=
      fun f hf => ⟨(hPure f hf).nonempty, (hPure f hf).helper⟩
    exact ⟨m_t, fs, hTab, hP, plan_new r hHas hReal, hPure⟩

/-- Lift a `PureStepSpec` through `applyStepsPlanned`. -/
theorem planned_pure_ships {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop}
    (spec : PureStepSpec target P) (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module),
      applyStepsPlanned n steps_ pending m = .ok out →
      target ∈ pending.toList ++ steps_ →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        P m_t fs ∧ Has out.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f := by
  induction steps_ with
  | nil =>
    intro pending m out ok mem
    rw [applyStepsPlanned] at ok
    exact plan_pure_ships spec (by simpa using mem) ok
  | cons s xs ih =>
    intro pending m out ok mem
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      have hTabA : ClosureTables.tables (helperTailCalls n a) = ClosureTables.tables m :=
        (show ClosureTables.tables (helperTailCalls n a) = ClosureTables.tables a from rfl).trans
          (ClosureTables.persistent _ _ _ first)
      by_cases now : target ∈ pending.toList
      · obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ := plan_pure_ships spec now first
        have hGrp := PureCoreHelper.group_list hPure
        exact ⟨m_t, fs, hTab, hP,
          planned_keeps n hGrp xs #[] _ _ run (hHas.stay hGrp (tails_stay n a)), hPure⟩
      · have later : target ∈ xs := by
          rcases List.mem_append.mp mem with h | h
          · exact absurd h now
          · rcases List.mem_cons.mp h with rfl | h
            · rw [spec.notTail] at tail; cases tail
            · exact h
        obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ := ih #[] _ _ run (by simpa using later)
        exact ⟨m_t, fs, hTab.trans hTabA, hP, hHas, hPure⟩
    split at ok
    · next mat =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have hTabB : ClosureTables.tables b = ClosureTables.tables m :=
        (ClosureTables.step s a b second).trans (ClosureTables.persistent _ _ _ first)
      by_cases now : target ∈ pending.toList
      · obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ := plan_pure_ships spec now first
        have hGrp := PureCoreHelper.group_list hPure
        exact ⟨m_t, fs, hTab, hP,
          planned_keeps n hGrp xs #[] _ _ run (hHas.stay hGrp (step s a b second)), hPure⟩
      · have later : target ∈ xs := by
          rcases List.mem_append.mp mem with h | h
          · exact absurd h now
          · rcases List.mem_cons.mp h with rfl | h
            · rw [spec.notMat] at mat; cases mat
            · exact h
        obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ := ih #[] _ _ run (by simpa using later)
        exact ⟨m_t, fs, hTab.trans hTabB, hP, hHas, hPure⟩
    · exact ih _ _ _ ok (by simpa using mem)

/-- Lift a `PureStepSpec` through `ResidentLinker.linkModule`. -/
theorem linkModule_pure_ships {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop}
    (spec : PureStepSpec target P) {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} (once : policy.validateEachStep = false)
    (mem : target ∈ policy.steps.toList)
    (ok : ResidentLinker.linkModule policy m = .ok out) :
    ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
      P m_t fs ∧ Kept out.functions fs := by
  unfold ResidentLinker.linkModule at ok
  rw [once] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  have core : ∀ routed s x : Fir.Wasm.Module, ClosureTables.tables routed = ClosureTables.tables m →
      sourceTailCalls policy.steps (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }
        else { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }) = .ok s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        P m_t fs ∧ Has x.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f := by
    intro routed s x hRoute hTails hPlan
    have hTabS : ClosureTables.tables s = ClosureTables.tables m := by
      refine (ClosureTables.sourceTails hTails).trans (Eq.trans ?_ hRoute)
      split <;> rfl
    obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ := planned_pure_ships spec _ _ #[] s x hPlan (by simpa using mem)
    exact ⟨m_t, fs, hTab.trans hTabS, hP, hHas, hPure⟩
  split at ok
  case h_2 => cases ok
  cases pub : policy.publicExports with
  | none =>
    simp only [pub] at ok
    obtain ⟨z, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, tails, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, hPlan, ok⟩ := bind_ok ok
    obtain ⟨z2, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨m_t, fs, hTab, hP, hHas, _⟩ := core m s _ rfl tails hPlan
    exact ⟨m_t, fs, hTab, hP, .of_has hHas⟩
  | some exports =>
    simp only [pub] at ok
    obtain ⟨routed, first, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, tails, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, hPlan, ok⟩ := bind_ok ok
    obtain ⟨y, pruned, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨m_t, fs, hTab, hP, hHas, hPure⟩ :=
      core routed s x (ClosureTables.route (mapError_ok first)) tails hPlan
    exact ⟨m_t, fs, hTab, hP,
      kept_prune_still hHas (fun f hf => (hPure f hf).still) (transform_ok pruned)⟩

/-- Lift a `PureStepSpec` through `ResidentPanicReport.link`. -/
theorem link_pure_ships {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop}
    (spec : PureStepSpec target P) {config : ResidentPanicReport.Config}
    {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (once : policy.validateEachStep = false)
    (mem : target ∈ policy.steps.toList)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
      P m_t fs ∧ Kept out.functions fs := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l :=
    mapError_ok linked
  have spec' : PureStepSpec target (fun m_t fs => P m_t fs ∧ ∀ f ∈ fs, Free f.name) :=
    ⟨spec.notTail, spec.notMat, fun m out h => by
      obtain ⟨fs, hP, hHas, hPure⟩ := spec.install m out h
      exact ⟨fs, ⟨hP, fun f hf => (hPure f hf).free⟩, hHas, hPure⟩⟩
  obtain ⟨m_t, fs, hTab, ⟨hP, hFree⟩, hKept⟩ := linkModule_pure_ships spec' (by exact once) (by exact mem) linked'
  exact ⟨m_t, fs, hTab.trans (ClosureTables.installFunctions first), hP,
    kept_post_link_free hKept hFree last⟩

/-! ## 4. Public helper classifiers and preserving `op ∈ m.runtimeOperations` up to `op`'s step -/

/-- Exact public mapping from supported small-scalar `.box`/`.unbox` runtime ops
to their emitted `ResidentScalarBox` helpers (matching `ResidentScalarBox.runtimeFunction`). -/
def scalarBoxFunction? : RuntimeOp → Option Function
  | .box .uint8 .tagged => some ResidentScalarBox.boxUInt8Function
  | .box .uint16 .tobject => some ResidentScalarBox.boxUInt16Function
  | .box .uint16 .tagged => some ResidentScalarBox.boxUInt16TaggedFunction
  | .box .uint32 .tobject => some ResidentScalarBox.boxUInt32Function
  | .box .uint64 .tobject => some ResidentScalarBox.boxUInt64Function
  | .box .uint64 .object => some ResidentScalarBox.boxUInt64ObjectFunction
  | .box .usize .tobject => some ResidentScalarBox.boxUSizeFunction
  | .unbox .uint8 => some ResidentScalarBox.unboxUInt8Function
  | .unbox .uint16 => some ResidentScalarBox.unboxUInt16Function
  | .unbox .uint32 => some ResidentScalarBox.unboxUInt32Function
  | .unbox .uint64 => some ResidentScalarBox.unboxUInt64Function
  | .unbox .usize => some ResidentScalarBox.unboxUSizeFunction
  | _ => none

/-- Exact public mapping from supported float `.box`/`.unbox` runtime ops
to their emitted `ResidentFloat` helpers. -/
def floatBoxUnboxFunction? : RuntimeOp → Option Function
  | .box .float32 .object => some ResidentFloat.float32BoxFunction
  | .unbox .float32 => some ResidentFloat.float32UnboxFunction
  | .box .float .object => some ResidentFloat.boxFunction
  | .unbox .float => some ResidentFloat.unboxFunction
  | _ => none

/-- Exact descriptor-index map constructed by `ResidentClosureAllocation.internalizePartialApplications`. -/
def descriptorIndexMap (descriptors : Array (Array AbiKind)) : Std.HashMap (Array AbiKind) Nat :=
  descriptors.mapIdx (fun index descriptor => (descriptor, index))
    |>.foldl (init := Std.HashMap.emptyWithCapacity descriptors.size)
      fun indices entry => indices.insert entry.1 entry.2

/-! ### 4a. Preserving `ProbeOp` through every non-tail-call, non-materialized step via `HelperStays.step_track` -/

/-- `op` is in `m.runtimeOperations`, witnessed by a probe cell at `(fi, ii)`. -/
private def ProbeOp (op : RuntimeOp) (fi ii : Nat) (m : Fir.Wasm.Module) : Prop :=
  op ∈ m.runtimeOperations ∧
  ∃ f, m.functions[fi]? = some f ∧ Cells f ∧
    ∃ l, f.body[ii]? = some (.block l [.call (.runtime op)])

private theorem collectRuntimeOps_of_probe {op : RuntimeOp} {fi ii : Nat}
    {fs : Array Function} {f : Function} {l : FVarId}
    (hAt : fs[fi]? = some f) (hBAt : f.body[ii]? = some (.block l [.call (.runtime op)])) :
    op ∈ Fir.Wasm.collectRuntimeOps fs := by
  have hFromMem : ∀ (xs : List Instruction),
      Instruction.block l [.call (.runtime op)] ∈ xs → CallsRuntime op xs := by
    intro xs hx
    induction xs with
    | nil => cases hx
    | cons i is ih =>
      rw [CallsRuntime]
      rcases List.mem_cons.mp hx with rfl | hRest
      · exact .inl (by simp only [CallsRuntimeOne, CallsRuntime]; exact .inl trivial)
      · exact .inr (ih hRest)
  exact collectRuntimeOps_of_callsRuntime (Array.mem_of_getElem? hAt)
    (hFromMem f.body (List.mem_of_getElem? hBAt))

private theorem probeModule_probeOp {op : RuntimeOp} {m : Fir.Wasm.Module} {i : Nat}
    (hMem : op ∈ m.runtimeOperations)
    (hAt : (planTargets m)[i]? = some (.runtime op)) :
    ProbeOp op m.functions.size i (probeModule m) := by
  let probe : Function := {
    name := rewriteProbeName, params := #[], results := #[], locals := #[]
    body := (planTargets m).toList.zipIdx.map fun (t, j) => Instruction.block (rewriteProbeLabel j) [.call t] }
  have hFnAt : (probeModule m).functions[m.functions.size]? = some probe := by
    unfold probeModule
    dsimp only
    rw [← Array.size_map (f := fun f : Function => { f with body := [] }), Array.getElem?_push_size]
  have hCells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide +kernel, fun x hx => by
    obtain ⟨⟨t, j⟩, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨rewriteProbeLabel j, [.call t], rfl⟩⟩
  have hBAt : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.runtime op)]) := by
    dsimp only [probe]
    rw [List.getElem?_map]
    have hZ : ((planTargets m).toList.zipIdx)[i]? = some (.runtime op, i) := by
      rw [List.getElem?_zipIdx]
      have hL : (planTargets m).toList[i]? = some (.runtime op) := by simpa using hAt
      simp [hL]
    rw [hZ]; rfl
  exact ⟨hMem, probe, hFnAt, hCells, rewriteProbeLabel i, hBAt⟩

private theorem probeModule_probeOp_of_mem {op : RuntimeOp} {m : Fir.Wasm.Module}
    (hMem : op ∈ m.runtimeOperations) :
    ∃ i, ProbeOp op m.functions.size i (probeModule m) := by
  have hTgt : CallTarget.runtime op ∈ planTargets m :=
    Array.mem_append_left _ (Array.mem_map_of_mem hMem)
  obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hTgt
  exact ⟨i, probeModule_probeOp hMem hAt⟩

private abbrev KeepsROp (op : RuntimeOp) (m out : Fir.Wasm.Module) : Prop :=
  op ∈ m.runtimeOperations → op ∈ Fir.Wasm.collectRuntimeOps out.functions → op ∈ out.runtimeOperations

section StepRuntimeOps

section
open private internalizeOperation internalizeOperationUnchecked
  internalizeOperationWithCallSiteRewrites internalizeOperationsUnchecked
  isClosureApplicationOperation installClosureApplicationGlobals
  validateInput validateOutput RuntimeBinding RuntimeBinding.operation
  from Fir.Wasm.Emit.ResidentRuntime

private theorem runtime_unchecked_keepsROp {op : RuntimeOp} {t : RuntimeOp} {n : Name} {fn : Function}
    (m : Fir.Wasm.Module) :
    Post (fun out => op ∈ Fir.Wasm.collectRuntimeOps out.functions → op ∈ out.runtimeOperations)
      (internalizeOperationUnchecked t n fn m) := by
  unfold internalizeOperationUnchecked; step_post; all_goals exact id

private theorem runtime_batch_keepsROp {op : RuntimeOp} {bs : Array RuntimeBinding}
    (hNo : ∀ b ∈ bs, RuntimeBinding.operation b ≠ op) (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure fun h _ => h) (fun _ => ?_)
  step_post
  all_goals
    intro h _
    refine updateRuntimeOps_mem h fun r hr => ?_
    obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp hr
    exact hNo b hb

private theorem getTag_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentRuntime.internalizeGetTag m false) := by
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
    validateInput validateOutput
  simp only [Bool.false_eq_true, ite_false]
  step_post
  exact fun _ h => runtime_unchecked_keepsROp _ _ ‹_› h

private theorem isShared_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentRuntime.internalizeIsShared m false) := by
  unfold ResidentRuntime.internalizeIsShared internalizeOperation validateInput validateOutput
  simp only [Bool.false_eq_true, ite_false]
  step_post
  exact fun _ h => runtime_unchecked_keepsROp _ _ ‹_› h

private theorem getObjTagNat_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentRuntime.internalizeGetObjTagNat m false) := by
  unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
  simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals exact fun h _ => h

private theorem readProjections_keepsROp {op : RuntimeOp}
    (hFree : ResidentRuntime.supportsReadProjection op = false) (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentRuntime.internalizeReadProjections m false) := by
  unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
  simp only [Bool.false_eq_true, ite_false]
  step_post
  refine runtime_batch_keepsROp ?_ m _ ‹_›
  intro b hb hEq
  obtain ⟨x, hx, hbx⟩ := array_mapM_mem_local ‹_› b hb
  have hS := (Array.mem_filter.mp hx).2
  have hOpEq : RuntimeBinding.operation b = x :=
    post_of (P := fun b' => RuntimeBinding.operation b' = x) hbx (by step_post)
  rw [hOpEq] at hEq; rw [hEq, hFree] at hS; cases hS

private theorem closureProjections_keepsROp {op : RuntimeOp}
    (hFree : ResidentRuntime.supportsClosureProjection op = false) (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentRuntime.internalizeClosureProjections m false) := by
  unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
  simp only [Bool.false_eq_true, ite_false]
  step_post
  intro hOp hColl
  have hInt := ‹internalizeOperationsUnchecked _ _ = Except.ok _›
  refine runtime_batch_keepsROp ?_ _ _ hInt (by
    split
    · unfold installClosureApplicationGlobals; exact hOp
    · exact hOp) hColl
  intro b hb hEq
  obtain ⟨x, hx, hbx⟩ := array_mapM_mem_local ‹_› b hb
  have hS := (Array.mem_filter.mp hx).2
  have hOpEq : RuntimeBinding.operation b = x :=
    post_of (P := fun b' => RuntimeBinding.operation b' = x) hbx (by step_post)
  rw [hOpEq] at hEq; rw [hEq, hFree] at hS; cases hS

private theorem closureMatches_keepsROp {op : RuntimeOp}
    (hFree : ResidentRuntime.isClosureMatch op = false) (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentRuntime.internalizeClosureMatches m false) := by
  unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput
  simp only [Bool.false_eq_true, ite_false]
  step_post
  all_goals first
    | with_reducible exact fun h _ => h
    | (intro hOp hColl
       have hInt := ‹internalizeOperationsUnchecked _ _ = Except.ok _›
       refine runtime_batch_keepsROp ?_ _ _ hInt (collectRuntimeOpsFrom_mono hOp) hColl
       intro b hb hEq
       obtain ⟨x, hx, hbx⟩ := array_mapM_mem_local ‹_› b hb
       have hS := (Array.mem_filter.mp hx).2
       have hOpEq : RuntimeBinding.operation b = x :=
         post_of (P := fun b' => RuntimeBinding.operation b' = x) hbx (by step_post)
       rw [hOpEq] at hEq; rw [hEq, hFree] at hS; cases hS)
end

section
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
private theorem literal_matching_keepsROp {op : RuntimeOp} {pred : RuntimeOp → Bool}
    (hFalse : pred op = false) (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (internalizeMatching pred m false) := by
  unfold internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  step_post
  intro h _
  refine updateRuntimeOps_mem h fun r hr hEq => ?_
  have hP := (Array.mem_filter.mp hr).2
  rw [hEq, hFalse] at hP; cases hP
end

section
open private internalizeBindings from Fir.Wasm.Emit.ResidentMutation
private theorem mutation_bindings_keepsROp {op : RuntimeOp} (bs) (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (internalizeBindings bs m) := by
  unfold internalizeBindings; step_post; exact fun _ h => h
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentFixedWidth
private theorem fixedWidth_selected_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (KeepsROp op m) (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible exact fun _ h => h
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentString
private theorem string_selected_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (KeepsROp op m) (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible exact fun _ h => h
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentFallback
private theorem fallback_selected_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (KeepsROp op m) (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  step_post; with_reducible exact fun h _ => h
end

section
open private internalizeSelected CallValidation from Fir.Wasm.Emit.ResidentArray
private theorem array_selected_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) (ds : Array Name)
    (k : CallValidation) :
    Post (KeepsROp op m) (internalizeSelected m ds k false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible exact fun _ h => h
end

section
open private internalizeSelected CallValidation from Fir.Wasm.Emit.ResidentByteArray
private theorem byteArray_selected_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) (ds : Array Name)
    (k : CallValidation) :
    Post (fun out => op ∈ Fir.Wasm.collectRuntimeOps out.functions → op ∈ out.runtimeOperations)
      (internalizeSelected m ds k false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible exact id
end

private theorem numericStrict_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentNumeric.internalize m false) := by
  unfold ResidentNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  step_post; with_reducible exact fun h _ => h

private theorem numericAvailable_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentNumeric.internalizeAvailable m false) := by
  unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; with_reducible exact fun h _ => h

private theorem bigNumeric_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentBigNumeric.internalize m false) := by
  unfold ResidentBigNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  step_post; with_reducible exact fun h _ => h

private theorem natArithmetic_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentNatArithmetic.internalizeAvailable m false) := by
  unfold ResidentNatArithmetic.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible first | exact fun _ h => h | exact fun h _ => h

private theorem natModStrict_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentNatMod.internalize m false) := by
  unfold ResidentNatMod.internalize; simp only [Bool.false_eq_true, ite_false]
  step_post; with_reducible exact fun _ h => h

private theorem natModAvailable_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentNatMod.internalizeAvailable m false) := by
  unfold ResidentNatMod.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals first | with_reducible exact fun h _ => h | exact natModStrict_keepsROp m

private theorem natShift_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentNatShift.internalizeAvailable m false) := by
  unfold ResidentNatShift.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible first | exact fun _ h => h | exact fun h _ => h

private theorem platform_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentPlatform.internalizeAvailable m false) := by
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible first | exact fun _ h => h | exact fun h _ => h

private theorem usize_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentUSize.internalizeAvailable m false) := by
  unfold ResidentUSize.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible exact fun _ h => h

private theorem hash_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentHash.internalizeAvailable m false) := by
  unfold ResidentHash.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible first | exact fun _ h => h | exact fun h _ => h

private theorem name_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentName.internalizeAvailable m false) := by
  unfold ResidentName.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible first | exact fun _ h => h | exact fun h _ => h

private theorem floatStrict_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentFloat.internalize m false) := by
  unfold ResidentFloat.internalize; simp only [Bool.false_eq_true, ite_false]
  step_post; with_reducible exact fun _ h => h

private theorem floatAvailable_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentFloat.internalizeAvailable m false) := by
  unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible first | exact fun _ h => h | exact fun h _ => h

private theorem releases_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentRelease.internalizeReleases m false) := by
  unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]
  step_post; with_reducible exact fun _ h => h

private theorem scalarBoxes_keepsROp {op : RuntimeOp} (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (ResidentScalarBox.internalizeAvailable m false) := by
  unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  step_post; all_goals with_reducible exact fun _ h => h

/-- Every non-tail-call, non-materialized linker step that does not touch `op` preserves
`op ∈ runtimeOperations` whenever `op` still appears in `collectRuntimeOps out.functions`. -/
private theorem step_preserves_runtimeOps {op : RuntimeOp} {s : ResidentLinker.Step}
    (hNotTail : isTailCallStep s = false) (hNotMat : requiresMaterializedBodies s = false)
    (hFree : touches s op = false) (m : Fir.Wasm.Module) :
    Post (KeepsROp op m) (applyStep false s m) := by
  cases s with
  | directSelfTailCallsRequired | directSelfTailCallsAvailable =>
    simp [isTailCallStep] at hNotTail
  | cacheSets =>
    simp [requiresMaterializedBodies] at hNotMat
  | getTag =>
    unfold applyStep; exact HelperExports.transform_post (getTag_keepsROp m)
  | isShared =>
    unfold applyStep; exact HelperExports.transform_post (isShared_keepsROp m)
  | getObjTagNatAvailable =>
    unfold applyStep; exact HelperExports.transform_post (getObjTagNat_keepsROp m)
  | readProjections =>
    unfold applyStep; exact HelperExports.transform_post (readProjections_keepsROp hFree m)
  | closureProjections =>
    unfold applyStep; exact HelperExports.transform_post (closureProjections_keepsROp hFree m)
  | closureMatches =>
    unfold applyStep; exact HelperExports.transform_post (closureMatches_keepsROp hFree m)
  | allocator =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]
    step_post; all_goals exact fun h _ => h
  | constructors =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]
    step_post
    intro h _
    refine updateRuntimeOps_mem h fun r hr hEq => ?_
    have hS := (Array.mem_filter.mp hr).2
    rw [hEq] at hS; simp [touches] at hFree; rw [hFree] at hS; cases hS
  | immediateNaturals =>
    unfold applyStep; exact HelperExports.transform_post (literal_matching_keepsROp hFree m)
  | stringLiterals =>
    unfold applyStep; exact HelperExports.transform_post (literal_matching_keepsROp hFree m)
  | partialApplications =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentClosureAllocation.internalizePartialApplications; simp only [Bool.false_eq_true, ite_false]
    step_post
    intro h _
    refine updateRuntimeOps_mem h fun r hr hEq => ?_
    have hS := (Array.mem_filter.mp hr).2
    rw [hEq] at hS; simp [touches] at hFree; rw [hFree] at hS; cases hS
  | setters =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
    step_post; exact mutation_bindings_keepsROp _ m _ ‹_›
  | tagSetters =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
    step_post; exact mutation_bindings_keepsROp _ m _ ‹_›
  | increments =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]
    step_post; exact fun _ h => h
  | releases =>
    unfold applyStep; exact HelperExports.transform_post (releases_keepsROp m)
  | scalarBoxesAvailable =>
    unfold applyStep; exact HelperExports.transform_post (scalarBoxes_keepsROp m)
  | numericStrict =>
    unfold applyStep; exact HelperExports.transform_post (numericStrict_keepsROp m)
  | numericAvailable =>
    unfold applyStep; exact HelperExports.transform_post (numericAvailable_keepsROp m)
  | bigNumeric =>
    unfold applyStep; exact HelperExports.transform_post (bigNumeric_keepsROp m)
  | natArithmeticAvailable =>
    unfold applyStep; exact HelperExports.transform_post (natArithmetic_keepsROp m)
  | fixedWidthAvailable =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentFixedWidth.internalizeAvailable
    step_post; all_goals first | with_reducible exact fun h _ => h | exact fixedWidth_selected_keepsROp m _
  | stringOperations =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentString.internalize; exact string_selected_keepsROp m _
  | stringOperationsAvailable =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentString.internalizeAvailable
    step_post; all_goals first | with_reducible exact fun h _ => h | exact string_selected_keepsROp m _
  | hashAvailable =>
    unfold applyStep; exact HelperExports.transform_post (hash_keepsROp m)
  | nameAvailable =>
    unfold applyStep; exact HelperExports.transform_post (name_keepsROp m)
  | fallbacks =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentFallback.internalize; exact fallback_selected_keepsROp m _
  | fallbacksAvailable =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentFallback.internalizeAvailable
    step_post; all_goals first | with_reducible exact fun h _ => h | exact fallback_selected_keepsROp m _
  | floatStrict =>
    unfold applyStep; exact HelperExports.transform_post (floatStrict_keepsROp m)
  | floatAvailable =>
    unfold applyStep; exact HelperExports.transform_post (floatAvailable_keepsROp m)
  | arraysStrict =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentArray.internalize; exact array_selected_keepsROp m _ _
  | arraysAvailable =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentArray.internalizeAvailable
    step_post; exact array_selected_keepsROp m _ _
  | arraysTrustedStrict =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentArray.internalizeTrusted; exact array_selected_keepsROp m _ _
  | arraysTrustedAvailable =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentArray.internalizeAvailableTrusted
    step_post; exact array_selected_keepsROp m _ _
  | byteArraysAvailable =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentByteArray.internalizeAvailable
    step_post; all_goals first
      | with_reducible exact fun h _ => h
      | exact Post.imp (byteArray_selected_keepsROp _ _ _) (fun f _ h => f h)
  | byteArraysTrustedAvailable =>
    unfold applyStep; refine HelperExports.transform_post ?_
    unfold ResidentByteArray.internalizeAvailableTrusted
    step_post; all_goals first
      | with_reducible exact fun h _ => h
      | exact Post.imp (byteArray_selected_keepsROp _ _ _) (fun f _ h => f h)
  | natModStrict =>
    unfold applyStep; exact HelperExports.transform_post (natModStrict_keepsROp m)
  | natModAvailable =>
    unfold applyStep; exact HelperExports.transform_post (natModAvailable_keepsROp m)
  | natShiftAvailable =>
    unfold applyStep; exact HelperExports.transform_post (natShift_keepsROp m)
  | platformAvailable =>
    unfold applyStep; exact HelperExports.transform_post (platform_keepsROp m)
  | usizeAvailable =>
    unfold applyStep; exact HelperExports.transform_post (usize_keepsROp m)

end StepRuntimeOps

private theorem step_preserves_probeOp {op : RuntimeOp} {s : ResidentLinker.Step}
    {fi ii : Nat} {m out : Fir.Wasm.Module}
    (hNotTail : isTailCallStep s = false) (hNotMat : requiresMaterializedBodies s = false)
    (hFree : touches s op = false)
    (hProbe : ProbeOp op fi ii m) (ok : applyStep false s m = .ok out) :
    ProbeOp op fi ii out := by
  obtain ⟨hOp, f, hAt, hCells, l, hBAt⟩ := hProbe
  have hTrack := HelperStays.step_track (W := (· = op)) hNotTail
    (fun o e => by rw [e]; exact hFree) m out ok
  obtain ⟨g, hGAt, hLink⟩ := hTrack fi f hAt
  have hBeside := hLink.cells hCells
  have hGBAt := hBeside.stays ii l [.call (.runtime op)] hBAt
    (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)
  have hColl := collectRuntimeOps_of_probe hGAt hGBAt
  have hOpOut := step_preserves_runtimeOps hNotTail hNotMat hFree m out ok hOp hColl
  exact ⟨hOpOut, g, hGAt, hBeside.cells, l, hGBAt⟩

section CacheAndSpecializeOpPres
open private rewriteInstruction rewriteFunction installCacheAwareRewind from Fir.Wasm.Emit.ResidentCache
open private specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease

private theorem installCacheAwareRewind_hasOpCall {op : RuntimeOp} (a : Fir.Wasm.Module) (idx : Nat) :
    Post (fun b => HasOpCall op a → HasOpCall op b) (installCacheAwareRewind a idx) := by
  unfold installCacheAwareRewind
  step_post
  rintro ⟨hMem, f, hf, hNeR, hC⟩
  exact ⟨hMem, f, Array.mem_map.mpr ⟨f, hf, by simp [hNeR]⟩, hNeR, hC⟩

private theorem cacheSets_hasOpCall {op : RuntimeOp}
    (hPres : ResidentCache.isCacheSet op = false) (m : Fir.Wasm.Module) :
    Post (fun out => HasOpCall op m → HasOpCall op out) (ResidentCache.internalizeCacheSets m false) := by
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  step_post
  all_goals
    first
    | exact id
    | (have hNoOp : ∀ (p : RuntimeOp × Name),
           p ∈ ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map
             fun (r, i) => (r, ResidentCache.cacheSetName i)) → p.1 ≠ op := by
         intro p hp hEq
         obtain ⟨⟨r, idx⟩, hr, rfl⟩ := List.mem_map.mp hp
         have hrIn : r ∈ m.runtimeOperations.filter ResidentCache.isCacheSet :=
           Array.mem_toList_iff.mp (mem_of_mem_zipIdx hr)
         have hS := (Array.mem_filter.mp hrIn).2
         dsimp only at hEq; rw [hEq, hPres] at hS; cases hS
       have hRew : ∀ (a : Fir.Wasm.Module),
           (∀ g ∈ m.functions.map (rewriteFunction ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map
             fun (r, i) => (r, ResidentCache.cacheSetName i))), g ∈ a.functions) →
           a.runtimeOperations = Fir.Wasm.collectRuntimeOps a.functions →
           HasOpCall op m → HasOpCall op a := by
         rintro a hSub hROps ⟨_, f, hf, hNeR, hC⟩
         let g := rewriteFunction ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map
           fun (r, i) => (r, ResidentCache.cacheSetName i)) f
         have hg : g ∈ a.functions := hSub g (Array.mem_map_of_mem hf)
         have hCG : CallsRuntime op g.body :=
           rewriter_preserves_callsRuntime (Rewriter.mapCalls _ _)
             (by rw [Instruction.mapCalls_table, list_find?_none_of_ne _ hNoOp])
             f.body hC
         exact ⟨hROps ▸ collectRuntimeOps_of_callsRuntime hg hCG, g, hg, hNeR, hCG⟩
       first
       | exact fun hHas => installCacheAwareRewind_hasOpCall _ _ _ ‹installCacheAwareRewind _ _ = Except.ok _›
           (hRew _ (fun _ h => by repeat' first | exact h | (apply Array.mem_append_left)) rfl hHas)
       | exact fun hHas => hRew _ (fun _ h => by repeat' first | exact h | (apply Array.mem_append_left)) rfl hHas)

private theorem specializeCheckedDecrementInstructions_preserves_op {op : RuntimeOp}
    (hNotDec : ∀ a c o, op ≠ .dec a c o) (ls : LocalKinds) :
    ∀ p : List Instruction, CallsRuntime op p →
      CallsRuntime op (specializeCheckedDecrementInstructions ls p)
  | p, h => by
    rw [specializeCheckedDecrementInstructions.eq_def]
    split
    · rw [CallsRuntime] at h; exact h.elim
    · next value a o rest =>
      have hRest : CallsRuntime op rest := by
        rw [CallsRuntime] at h
        rcases h with h1 | h2
        · simp only [CallsRuntimeOne] at h1
        · rw [CallsRuntime] at h2
          rcases h2 with hDec | hR
          · simp only [CallsRuntimeOne] at hDec; exact absurd hDec.symm (hNotDec a true o)
          · exact hR
      have ih := specializeCheckedDecrementInstructions_preserves_op hNotDec ls rest hRest
      split
      · exact ih
      · rw [CallsRuntime]; right; rw [CallsRuntime]; right; exact ih
    · next i' rest _ =>
      dsimp only
      rw [CallsRuntime] at h ⊢
      rcases h with h1 | h2
      · left
        cases i' <;> simp only [CallsRuntimeOne] at h1 ⊢
        · cases ‹CallTarget› with
          | declaration _ => simp only [CallsRuntimeOne] at h1
          | runtime _ => exact h1
        · exact specializeCheckedDecrementInstructions_preserves_op hNotDec ls _ h1
        · exact specializeCheckedDecrementInstructions_preserves_op hNotDec ls _ h1
        · rcases h1 with ha | hb
          · exact .inl (specializeCheckedDecrementInstructions_preserves_op hNotDec ls _ ha)
          · exact .inr (specializeCheckedDecrementInstructions_preserves_op hNotDec ls _ hb)
      · exact .inr (specializeCheckedDecrementInstructions_preserves_op hNotDec ls rest h2)
termination_by p => sizeOf p

private theorem specializeCheckedDecrements_hasOpCall {op : RuntimeOp}
    (hNotDec : ∀ a c o, op ≠ .dec a c o) {m : Fir.Wasm.Module} (hHas : HasOpCall op m) :
    HasOpCall op (ResidentRelease.specializeCheckedDecrements m) := by
  obtain ⟨_, f, hf, hNeR, hC⟩ := hHas
  have hMem : ResidentRelease.specializeCheckedDecrementFunction f ∈
      (ResidentRelease.specializeCheckedDecrements m).functions :=
    Array.mem_map_of_mem hf
  have hC' : CallsRuntime op (ResidentRelease.specializeCheckedDecrementFunction f).body :=
    specializeCheckedDecrementInstructions_preserves_op hNotDec _ f.body hC
  exact ⟨collectRuntimeOps_of_callsRuntime hMem hC', _, hMem, hNeR, hC'⟩

end CacheAndSpecializeOpPres

/-! ### 4b. Lifting `HasOpCall op` through `applyPersistentPlan` and `applyStepsPlanned` -/

private theorem applyPersistentPlan_runtimeOps {xs : Array ResidentLinker.Step}
    {m n : Fir.Wasm.Module} (hNonEmpty : xs.isEmpty = false)
    (ok : applyPersistentPlan xs m = .ok n) :
    n.runtimeOperations = Fir.Wasm.collectRuntimeOps n.functions := by
  unfold applyPersistentPlan at ok
  rw [hNonEmpty] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  peel ok
  cases ok; rfl

private theorem plan_preserves_hasOpCall {op : RuntimeOp} {xs : Array ResidentLinker.Step}
    {m n : Fir.Wasm.Module}
    (hAll : ∀ s ∈ xs.toList, isTailCallStep s = false ∧ touches s op = false)
    (ok : applyPersistentPlan xs m = .ok n) (hHas : HasOpCall op m) : HasOpCall op n := by
  rcases persistentPlan xs m n ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact hHas
  · cases hE : xs.isEmpty with
    | true =>
      unfold applyPersistentPlan at ok; simp [hE] at ok; cases ok; exact hHas
    | false =>
      have hTrack := HelperStays.steps_track (W := (· = op)) xs.toList
        (fun s hs => ⟨(hAll s hs).1, fun o e => by rw [e]; exact (hAll s hs).2⟩)
        (probeModule m) p r.steps
      have hCodeOp : CallsRuntime op (planCode plan (.runtime op)) := by
        rcases r.code (.runtime op) with hKeep | ⟨i, l, hTAt, hPAt⟩
        · rw [hKeep, CallsRuntime, CallsRuntimeOne]; exact .inl rfl
        · obtain ⟨_, probe, hFnAt, hCells, l0, hBAt⟩ := probeModule_probeOp hHas.1 hTAt
          obtain ⟨pf, hPfAt, hLink⟩ := hTrack m.functions.size probe hFnAt
          have hBAt' := (hLink.cells hCells).stays i l0 [.call (.runtime op)] hBAt
            (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)
          have hPfEq : pf = p.functions[m.functions.size]! := by
            have hLt : m.functions.size < p.functions.size := by
              cases Nat.lt_or_ge m.functions.size p.functions.size with
              | inl h => exact h
              | inr h => rw [Array.getElem?_eq_none h] at hPfAt; cases hPfAt
            rw [Array.getElem?_eq_getElem hLt] at hPfAt
            rw [getElem!_pos p.functions _ hLt]
            exact (Option.some.inj hPfAt).symm
          rw [← hPfEq, hBAt'] at hPAt
          injection hPAt with hBlk
          injection hBlk with _ hBEq
          rw [← hBEq, CallsRuntime, CallsRuntimeOne]
          exact .inl rfl
      obtain ⟨_, f, hf, hNeR, hC⟩ := hHas
      obtain ⟨fs, hMapM, hFnsEq⟩ := r.functions
      obtain ⟨g, hg, hRew⟩ := mapM_image hMapM f hf
      have hOne : g.name = f.name ∧ CallsRuntime op g.body := by
        unfold rewriteFunctionBatch at hRew
        obtain ⟨x, hRes, hRew⟩ := bind_ok hRew
        have ⟨hXName, hXBody⟩ : x.name = f.name ∧ x.body = f.body := by
          have hR' := mapError_ok hRes
          unfold ResidentCallSite.reserveLocals at hR'
          obtain ⟨_, _, hEq⟩ := bind_ok hR'
          cases hEq
          dsimp only
          exact ⟨(refine_same _ f).name, (refine_same _ f).body⟩
        split at hRew
        · cases hRew; exact ⟨hXName, hXBody ▸ hC⟩
        · cases hRew
          refine ⟨hXName, ?_⟩
          dsimp only
          rw [batch_subst, hXBody]
          have hW : RewriterMany (subst (planCode plan)) (substOne (planCode plan)) := by
            constructor
            · intro q; exact subst_flatMap (planCode plan) q
            · intros; rw [substOne]
            · intros; rw [substOne]
            · intros; rw [substOne]
            · intro i a b d e; cases i <;> first
                | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
                | (exact absurd rfl (d _ _)) | (exact absurd rfl (e _ _))
                | (rw [substOne] <;> simp)
          exact rewriterMany_preserves_callsRuntime hW (by rw [substOne]; exact hCodeOp) f.body hC
      have hGInN : g ∈ n.functions := by rw [hFnsEq]; exact Array.mem_append_left _ hg
      have hROps := applyPersistentPlan_runtimeOps hE ok
      exact ⟨hROps ▸ collectRuntimeOps_of_callsRuntime hGInN hOne.2, g, hGInN,
        hOne.1.symm ▸ hNeR, hOne.2⟩

private theorem steps_pure_ships_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : PureStepSpec target P)
    {fi ii : Nat} :
    ∀ (pre post : List ResidentLinker.Step) (m p : Fir.Wasm.Module),
      (∀ s ∈ pre, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false) →
      ProbeOp op fi ii m →
      applySteps false (pre ++ target :: post) m = .ok p →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Has p.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f
  | [], post, m, p, _, hProbe, ok => by
    rw [List.nil_append, applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    obtain ⟨fs, hP, hHasF, hPure⟩ := spec.install m a first
    exact ⟨m, fs, rfl, hProbe.1, hP, hHasF.stay (PureCoreHelper.group_list hPure) (steps post a p run), hPure⟩
  | s :: pre, post, m, p, hAll, hProbe, ok => by
    rw [List.cons_append, applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    have hs := hAll s (List.mem_cons_self ..)
    have hProbeA := step_preserves_probeOp hs.1 hs.2.1 hs.2.2 hProbe first
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hPure⟩ :=
      steps_pure_ships_op spec pre post a p (fun s' hs' => hAll s' (List.mem_cons_of_mem _ hs')) hProbeA run
    exact ⟨m_t, fs, hTab.trans (ClosureTables.step s m a first), hOpIn, hP, hHasF, hPure⟩

private theorem plan_pure_ships_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : PureStepSpec target P)
    {xs : Array ResidentLinker.Step} {pre post : List ResidentLinker.Step}
    (eq : xs.toList = pre ++ target :: post)
    (hAll : ∀ s ∈ pre, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false)
    {m n : Fir.Wasm.Module} (hHas : HasOpCall op m) (ok : applyPersistentPlan xs m = .ok n) :
    ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
      op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Has n.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f := by
  rcases persistentPlan xs m n ok with ⟨none, _⟩ | ⟨p, plan, r⟩
  · have : xs.toList = [] := by simpa using none
    rw [this] at eq; simp at eq
  · obtain ⟨ii, hProbe⟩ := probeModule_probeOp_of_mem hHas.1
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hPure⟩ :=
      steps_pure_ships_op spec pre post (probeModule m) p hAll hProbe (eq ▸ r.steps)
    have hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true :=
      fun f hf => ⟨(hPure f hf).nonempty, (hPure f hf).helper⟩
    exact ⟨m_t, fs, hTab, hOpIn, hP, plan_new r hHasF hReal, hPure⟩

private theorem step_eq_cacheSets_of_mat {s : ResidentLinker.Step}
    (hNotTail : isTailCallStep s = false) (hMat : requiresMaterializedBodies s = true) :
    s = .cacheSets := by
  cases s <;> first | rfl | exact absurd hNotTail (by decide) | exact absurd hMat (by decide)

private theorem planned_pure_ships_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : PureStepSpec target P)
    (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module)
      (pre post : List ResidentLinker.Step),
      applyStepsPlanned n steps_ pending m = .ok out →
      (∀ s ∈ pending.toList, requiresMaterializedBodies s = false) →
      pending.toList ++ steps_ = pre ++ target :: post →
      (∀ s ∈ pre, isTailCallStep s = false ∧ touches s op = false) → HasOpCall op m →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Has out.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f := by
  induction steps_ with
  | nil =>
    intro pending m out pre post ok hPendNM eq hAll hHas
    rw [applyStepsPlanned] at ok
    have eqP : pending.toList = pre ++ target :: post := by simpa using eq
    have hPreNM : ∀ s ∈ pre, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false :=
      fun s hs => ⟨(hAll s hs).1, hPendNM s (by rw [eqP]; exact List.mem_append_left _ hs), (hAll s hs).2⟩
    exact plan_pure_ships_op spec eqP hPreNM hHas ok
  | cons s xs ih =>
    intro pending m out pre post ok hPendNM eq hAll hHas
    have splitList : s ≠ target →
        (∃ c, pending.toList = pre ++ target :: c ∧ post = c ++ s :: xs) ∨
        (∃ pre', pre = pending.toList ++ s :: pre' ∧ xs = pre' ++ target :: post) := by
      intro hNe
      rcases List.append_eq_append_iff.mp eq with ⟨a, h1, h2⟩ | ⟨c, h1, h2⟩
      · cases a with
        | nil => injection h2 with h2 _; exact absurd h2 hNe
        | cons x a =>
          injection h2 with hX hRest; subst hX
          exact .inr ⟨a, by simpa using h1, hRest⟩
      · cases c with
        | nil => injection h2 with h2 _; exact absurd h2.symm hNe
        | cons x c =>
          injection h2 with hX hRest; subst hX
          exact .inl ⟨c, h1, hRest⟩
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      rcases splitList (by rintro rfl; rw [spec.notTail] at tail; cases tail) with
        ⟨c, eqP, _⟩ | ⟨pre', hPreEq, _⟩
      · have hPreNM : ∀ x ∈ pre, isTailCallStep x = false ∧ requiresMaterializedBodies x = false ∧ touches x op = false :=
          fun x hx => ⟨(hAll x hx).1, hPendNM x (by rw [eqP]; exact List.mem_append_left _ hx), (hAll x hx).2⟩
        obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hPure⟩ := plan_pure_ships_op spec eqP hPreNM hHas first
        have hGrp := PureCoreHelper.group_list hPure
        exact ⟨m_t, fs, hTab, hOpIn, hP,
          planned_keeps n hGrp xs #[] _ _ run (hHasF.stay hGrp (tails_stay n a)), hPure⟩
      · have hNT := (hAll s (by rw [hPreEq]; simp)).1
        rw [tail] at hNT; cases hNT
    split at ok
    · next mat =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have hTabB : ClosureTables.tables b = ClosureTables.tables m :=
        (ClosureTables.step s a b second).trans (ClosureTables.persistent _ _ _ first)
      rcases splitList (by rintro rfl; rw [spec.notMat] at mat; cases mat) with
        ⟨c, eqP, _⟩ | ⟨pre', hPreEq, eqXs⟩
      · have hPreNM : ∀ x ∈ pre, isTailCallStep x = false ∧ requiresMaterializedBodies x = false ∧ touches x op = false :=
          fun x hx => ⟨(hAll x hx).1, hPendNM x (by rw [eqP]; exact List.mem_append_left _ hx), (hAll x hx).2⟩
        obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hPure⟩ := plan_pure_ships_op spec eqP hPreNM hHas first
        have hGrp := PureCoreHelper.group_list hPure
        exact ⟨m_t, fs, hTab, hOpIn, hP,
          planned_keeps n hGrp xs #[] _ _ run (hHasF.stay hGrp (step s a b second)), hPure⟩
      · have hAllPend : ∀ x ∈ pending.toList, isTailCallStep x = false ∧ touches x op = false := fun x hx =>
          hAll x (by rw [hPreEq]; exact List.mem_append_left _ hx)
        have hS := hAll s (by rw [hPreEq]; simp)
        have hAllPre' : ∀ x ∈ pre', isTailCallStep x = false ∧ touches x op = false := fun x hx =>
          hAll x (by rw [hPreEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        have hHasA := plan_preserves_hasOpCall hAllPend first hHas
        have hSIsCache : s = .cacheSets := step_eq_cacheSets_of_mat hS.1 mat
        subst hSIsCache
        have hHasB := cacheSets_hasOpCall hS.2 a b (transform_ok (by simpa [applyStep] using second)) hHasA
        obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hPure⟩ :=
          ih #[] _ _ pre' post run (fun _ h => nomatch h) (by simpa using eqXs) hAllPre' hHasB
        exact ⟨m_t, fs, hTab.trans hTabB, hOpIn, hP, hHasF, hPure⟩
    · next _ hNotMatS =>
      have hNM : requiresMaterializedBodies s = false := Bool.eq_false_iff.mpr hNotMatS
      have hPendNM' : ∀ x ∈ (pending.push s).toList, requiresMaterializedBodies x = false := by
        intro x hx
        rw [Array.toList_push] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hPendNM x h1
        · rw [List.mem_singleton.mp h2]; exact hNM
      exact ih _ _ _ pre post ok hPendNM' (by simpa using eq) hAll hHas

private theorem steps_core_ships_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : CoreStepSpec target P)
    {fi ii : Nat} :
    ∀ (pre post : List ResidentLinker.Step) (m p : Fir.Wasm.Module),
      (∀ s ∈ pre, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false) →
      ProbeOp op fi ii m →
      applySteps false (pre ++ target :: post) m = .ok p →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Has p.functions fs ∧ ∀ f ∈ fs, CoreHelper f
  | [], post, m, p, _, hProbe, ok => by
    rw [List.nil_append, applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    obtain ⟨fs, hP, hHasF, hCore⟩ := spec.install m a first
    have hStay : Has p.functions fs := fun f hf => by
      obtain ⟨k, hk, hSame⟩ := hHasF f hf
      obtain ⟨k', hk', hSame'⟩ := steps post a p run k hk (hSame.settled (hCore f hf).settled)
      exact ⟨k', hk', hSame.trans hSame'⟩
    exact ⟨m, fs, rfl, hProbe.1, hP, hStay, hCore⟩
  | s :: pre, post, m, p, hAll, hProbe, ok => by
    rw [List.cons_append, applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    have hs := hAll s (List.mem_cons_self ..)
    have hProbeA := step_preserves_probeOp hs.1 hs.2.1 hs.2.2 hProbe first
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
      steps_core_ships_op spec pre post a p (fun s' hs' => hAll s' (List.mem_cons_of_mem _ hs')) hProbeA run
    exact ⟨m_t, fs, hTab.trans (ClosureTables.step s m a first), hOpIn, hP, hHasF, hCore⟩

private theorem steps_alloc_then_core_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : CoreStepSpec target P)
    {fi ii : Nat} :
    ∀ (pre mid : List ResidentLinker.Step) (m p : Fir.Wasm.Module),
      applySteps false (pre ++ .allocator :: mid) m = .ok p →
      ∃ g, Has p.functions [ResidentAllocator.allocateFunction g] ∧
        (∀ pre2 post, mid = pre2 ++ target :: post →
          (∀ s ∈ pre ++ pre2, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false) →
          ProbeOp op fi ii m →
          ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
            op ∈ m_t.runtimeOperations ∧ P m_t fs ∧
            Has p.functions (ResidentAllocator.allocateFunction g :: fs) ∧ ∀ f ∈ fs, CoreHelper f)
  | [], mid, m, p, ok => by
    rw [List.nil_append, applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    obtain ⟨g, hAllocIn⟩ := alloc_step_has_alloc first
    have hAllocP := (has_singleton hAllocIn).stay (allocateFunction_group g) (steps mid a p run)
    refine ⟨g, hAllocP, fun pre2 post hMid hAll hProbe => ?_⟩
    have hProbeA := step_preserves_probeOp (s := .allocator) rfl rfl rfl hProbe first
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hFsP, hCore⟩ :=
      steps_core_ships_op spec pre2 post a p (by simpa using hAll) hProbeA (hMid ▸ run)
    refine ⟨m_t, fs, hTab.trans (ClosureTables.step .allocator m a first), hOpIn, hP, fun f hf => ?_, hCore⟩
    rcases List.mem_cons.mp hf with rfl | hMem
    · exact hAllocP _ (List.mem_cons_self ..)
    · exact hFsP f hMem
  | s :: pre, mid, m, p, ok => by
    rw [List.cons_append, applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    obtain ⟨g, hAllocP, hMore⟩ := steps_alloc_then_core_op spec pre mid a p run
    refine ⟨g, hAllocP, fun pre2 post hMid hAll hProbe => ?_⟩
    have hs := hAll s (List.mem_cons_self ..)
    have hProbeA := step_preserves_probeOp hs.1 hs.2.1 hs.2.2 hProbe first
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
      hMore pre2 post hMid (fun s' hs' => hAll s' (List.mem_cons_of_mem _ hs')) hProbeA
    exact ⟨m_t, fs, hTab.trans (ClosureTables.step s m a first), hOpIn, hP, hHasF, hCore⟩

private theorem plan_alloc_then_core_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : CoreStepSpec target P)
    {xs : Array ResidentLinker.Step} {pre mid : List ResidentLinker.Step}
    (eq : xs.toList = pre ++ .allocator :: mid) {m n : Fir.Wasm.Module}
    (ok : applyPersistentPlan xs m = .ok n) :
    ∃ g, Has n.functions [ResidentAllocator.allocateFunction g] ∧
      (∀ pre2 post, mid = pre2 ++ target :: post →
        (∀ s ∈ pre ++ pre2, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false) →
        HasOpCall op m →
        ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
          op ∈ m_t.runtimeOperations ∧ P m_t fs ∧
          Has n.functions (ResidentAllocator.allocateFunction g :: fs) ∧ ∀ f ∈ fs, CoreHelper f) := by
  rcases persistentPlan xs m n ok with ⟨none, _⟩ | ⟨p, plan, r⟩
  · have : xs.toList = [] := by simpa using none
    rw [this] at eq; simp at eq
  · obtain ⟨g, hAlloc, _⟩ := steps_alloc_then_core_op (op := op) (fi := 0) (ii := 0) spec pre mid (probeModule m) p (eq ▸ r.steps)
    have hAllocReal : ∀ f ∈ [ResidentAllocator.allocateFunction g], f.body ≠ [] ∧ isHelper f.name = true := by
      intro f hf; rw [List.mem_singleton.mp hf]; exact allocateFunction_real g
    refine ⟨g, plan_new r hAlloc hAllocReal, fun pre2 post hMid hAll hHas => ?_⟩
    obtain ⟨ii, hProbe⟩ := probeModule_probeOp_of_mem hHas.1
    obtain ⟨g', _, hMore⟩ := steps_alloc_then_core_op (op := op) (fi := m.functions.size) (ii := ii) spec pre mid (probeModule m) p (eq ▸ r.steps)
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ := hMore pre2 post hMid hAll hProbe
    have hFsReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true :=
      fun f hf => ⟨(hCore f hf).nonempty, (hCore f hf).helper⟩
    have hFsN := plan_new r (Has.sub_list hHasF fun _ hf => List.mem_cons_of_mem _ hf) hFsReal
    have hAllocN := plan_new r hAlloc hAllocReal
    refine ⟨m_t, fs, hTab, hOpIn, hP, fun f hf => ?_, hCore⟩
    rcases List.mem_cons.mp hf with rfl | hMem
    · exact hAllocN _ (List.mem_cons_self ..)
    · exact hFsN f hMem

private theorem plan_core_after_alloc_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : CoreStepSpec target P)
    {xs : Array ResidentLinker.Step} {pre post : List ResidentLinker.Step}
    (eq : xs.toList = pre ++ target :: post)
    (hAll : ∀ s ∈ pre, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false)
    {m n : Fir.Wasm.Module} {g : Nat} (hAlloc : Has m.functions [ResidentAllocator.allocateFunction g])
    (hHas : HasOpCall op m) (ok : applyPersistentPlan xs m = .ok n) :
    ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
      op ∈ m_t.runtimeOperations ∧ P m_t fs ∧
      Has n.functions (ResidentAllocator.allocateFunction g :: fs) ∧ ∀ f ∈ fs, CoreHelper f := by
  have hKeptAlloc := plan_keeps ok (allocateFunction_group g) hAlloc
  rcases persistentPlan xs m n ok with ⟨none, _⟩ | ⟨p, plan, r⟩
  · have : xs.toList = [] := by simpa using none
    rw [this] at eq; simp at eq
  · obtain ⟨ii, hProbe⟩ := probeModule_probeOp_of_mem hHas.1
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
      steps_core_ships_op spec pre post (probeModule m) p hAll hProbe (eq ▸ r.steps)
    have hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true :=
      fun f hf => ⟨(hCore f hf).nonempty, (hCore f hf).helper⟩
    have hFsN := plan_new r hHasF hReal
    refine ⟨m_t, fs, hTab, hOpIn, hP, fun f hf => ?_, hCore⟩
    rcases List.mem_cons.mp hf with rfl | hMem
    · exact hKeptAlloc _ (List.mem_cons_self ..)
    · exact hFsN f hMem

private theorem planned_core_after_alloc_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : CoreStepSpec target P)
    (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module) (g : Nat)
      (pre post : List ResidentLinker.Step),
      applyStepsPlanned n steps_ pending m = .ok out →
      (∀ s ∈ pending.toList, requiresMaterializedBodies s = false) →
      Has m.functions [ResidentAllocator.allocateFunction g] →
      pending.toList ++ steps_ = pre ++ target :: post →
      (∀ s ∈ pre, isTailCallStep s = false ∧ touches s op = false) → HasOpCall op m →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Has out.functions fs ∧ ∀ f ∈ fs, CoreHelper f := by
  induction steps_ with
  | nil =>
    intro pending m out g pre post ok hPendNM hAlloc eq hAll hHas
    rw [applyStepsPlanned] at ok
    have eqP : pending.toList = pre ++ target :: post := by simpa using eq
    have hPreNM : ∀ s ∈ pre, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false :=
      fun s hs => ⟨(hAll s hs).1, hPendNM s (by rw [eqP]; exact List.mem_append_left _ hs), (hAll s hs).2⟩
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
      plan_core_after_alloc_op spec eqP hPreNM hAlloc hHas ok
    exact ⟨m_t, fs, hTab, hOpIn, hP, Has.sub_list hHasF (fun f hf => List.mem_cons_of_mem _ hf), hCore⟩
  | cons s xs ih =>
    intro pending m out g pre post ok hPendNM hAlloc eq hAll hHas
    have splitList : s ≠ target →
        (∃ c, pending.toList = pre ++ target :: c ∧ post = c ++ s :: xs) ∨
        (∃ pre', pre = pending.toList ++ s :: pre' ∧ xs = pre' ++ target :: post) := by
      intro hNe
      rcases List.append_eq_append_iff.mp eq with ⟨a, h1, h2⟩ | ⟨c, h1, h2⟩
      · cases a with
        | nil => injection h2 with h2 _; exact absurd h2 hNe
        | cons x a =>
          injection h2 with hX hRest; subst hX
          exact .inr ⟨a, by simpa using h1, hRest⟩
      · cases c with
        | nil => injection h2 with h2 _; exact absurd h2.symm hNe
        | cons x c =>
          injection h2 with hX hRest; subst hX
          exact .inl ⟨c, h1, hRest⟩
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      rcases splitList (by rintro rfl; rw [spec.notTail] at tail; cases tail) with
        ⟨c, eqP, _⟩ | ⟨pre', hPreEq, _⟩
      · have hPreNM : ∀ x ∈ pre, isTailCallStep x = false ∧ requiresMaterializedBodies x = false ∧ touches x op = false :=
          fun x hx => ⟨(hAll x hx).1, hPendNM x (by rw [eqP]; exact List.mem_append_left _ hx), (hAll x hx).2⟩
        obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
          plan_core_after_alloc_op spec eqP hPreNM hAlloc hHas first
        have hGrp := CoreHelper.group_list hCore g
        have hOut := planned_keeps n hGrp xs #[] _ _ run (hHasF.stay hGrp (tails_stay n a))
        exact ⟨m_t, fs, hTab, hOpIn, hP, Has.sub_list hOut (fun f hf => List.mem_cons_of_mem _ hf), hCore⟩
      · have hNT := (hAll s (by rw [hPreEq]; simp)).1
        rw [tail] at hNT; cases hNT
    split at ok
    · next mat =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have hTabB : ClosureTables.tables b = ClosureTables.tables m :=
        (ClosureTables.step s a b second).trans (ClosureTables.persistent _ _ _ first)
      rcases splitList (by rintro rfl; rw [spec.notMat] at mat; cases mat) with
        ⟨c, eqP, _⟩ | ⟨pre', hPreEq, eqXs⟩
      · have hPreNM : ∀ x ∈ pre, isTailCallStep x = false ∧ requiresMaterializedBodies x = false ∧ touches x op = false :=
          fun x hx => ⟨(hAll x hx).1, hPendNM x (by rw [eqP]; exact List.mem_append_left _ hx), (hAll x hx).2⟩
        obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
          plan_core_after_alloc_op spec eqP hPreNM hAlloc hHas first
        have hGrp := CoreHelper.group_list hCore g
        have hOut := planned_keeps n hGrp xs #[] _ _ run (hHasF.stay hGrp (step s a b second))
        exact ⟨m_t, fs, hTab, hOpIn, hP, Has.sub_list hOut (fun f hf => List.mem_cons_of_mem _ hf), hCore⟩
      · have hAllPend : ∀ x ∈ pending.toList, isTailCallStep x = false ∧ touches x op = false := fun x hx =>
          hAll x (by rw [hPreEq]; exact List.mem_append_left _ hx)
        have hS := hAll s (by rw [hPreEq]; simp)
        have hAllPre' : ∀ x ∈ pre', isTailCallStep x = false ∧ touches x op = false := fun x hx =>
          hAll x (by rw [hPreEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        have hHasA := plan_preserves_hasOpCall hAllPend first hHas
        have hSIsCache : s = .cacheSets := step_eq_cacheSets_of_mat hS.1 mat
        subst hSIsCache
        have hHasB := cacheSets_hasOpCall hS.2 a b (transform_ok (by simpa [applyStep] using second)) hHasA
        have hAlloc' := (plan_keeps first (allocateFunction_group g) hAlloc).stay
          (allocateFunction_group g) (step .cacheSets a b second)
        obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
          ih #[] _ _ g pre' post run (fun _ h => nomatch h) hAlloc' (by simpa using eqXs) hAllPre' hHasB
        exact ⟨m_t, fs, hTab.trans hTabB, hOpIn, hP, hHasF, hCore⟩
    · next _ hNotMatS =>
      have hNM : requiresMaterializedBodies s = false := Bool.eq_false_iff.mpr hNotMatS
      have hPendNM' : ∀ x ∈ (pending.push s).toList, requiresMaterializedBodies x = false := by
        intro x hx
        rw [Array.toList_push] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hPendNM x h1
        · rw [List.mem_singleton.mp h2]; exact hNM
      exact ih _ _ _ g pre post ok hPendNM' hAlloc (by simpa using eq) hAll hHas

private theorem planned_core_ships_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : CoreStepSpec target P)
    (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module)
      (pre1 pre2 post : List ResidentLinker.Step),
      applyStepsPlanned n steps_ pending m = .ok out →
      (∀ s ∈ pending.toList, requiresMaterializedBodies s = false) →
      pending.toList ++ steps_ = pre1 ++ .allocator :: (pre2 ++ target :: post) →
      (∀ s ∈ pre1 ++ pre2, isTailCallStep s = false ∧ touches s op = false) → HasOpCall op m →
      ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
        op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Has out.functions fs ∧ ∀ f ∈ fs, CoreHelper f := by
  induction steps_ with
  | nil =>
    intro pending m out pre1 pre2 post ok hPendNM eq hAll hHas
    rw [applyStepsPlanned] at ok
    have eqP : pending.toList = pre1 ++ .allocator :: (pre2 ++ target :: post) := by simpa using eq
    have hPreNM : ∀ s ∈ pre1 ++ pre2, isTailCallStep s = false ∧ requiresMaterializedBodies s = false ∧ touches s op = false := by
      intro s hs
      have hS := hAll s hs
      refine ⟨hS.1, hPendNM s (by
        rw [eqP]
        rcases List.mem_append.mp hs with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2))), hS.2⟩
    obtain ⟨g, _, hMore⟩ := plan_alloc_then_core_op spec eqP ok
    obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ := hMore pre2 post rfl hPreNM hHas
    exact ⟨m_t, fs, hTab, hOpIn, hP, Has.sub_list hHasF (fun f hf => List.mem_cons_of_mem _ hf), hCore⟩
  | cons s xs ih =>
    intro pending m out pre1 pre2 post ok hPendNM eq hAll hHas
    have splitAlloc : s ≠ .allocator →
        (∃ c, pending.toList = pre1 ++ .allocator :: c ∧ pre2 ++ target :: post = c ++ s :: xs) ∨
        (∃ pre1', pre1 = pending.toList ++ s :: pre1' ∧ xs = pre1' ++ .allocator :: (pre2 ++ target :: post)) := by
      intro hNe
      rcases List.append_eq_append_iff.mp eq with ⟨a, h1, h2⟩ | ⟨c, h1, h2⟩
      · cases a with
        | nil => injection h2 with h2 _; exact absurd h2 hNe
        | cons x a =>
          injection h2 with hX hRest; subst hX
          exact .inr ⟨a, by simpa using h1, hRest⟩
      · cases c with
        | nil => injection h2 with h2 _; exact absurd h2.symm hNe
        | cons x c =>
          injection h2 with hX hRest; subst hX
          exact .inl ⟨c, h1, hRest⟩
    have splitTarget : s ≠ target → ∀ c, pre2 ++ target :: post = c ++ s :: xs →
        (∃ d, c = pre2 ++ target :: d ∧ post = d ++ s :: xs) ∨
        (∃ pre2', pre2 = c ++ s :: pre2' ∧ xs = pre2' ++ target :: post) := by
      intro hNe c eq2
      rcases List.append_eq_append_iff.mp eq2.symm with ⟨a, h1, h2⟩ | ⟨d, h1, h2⟩
      · cases a with
        | nil => injection h2 with h2 _; exact absurd h2 hNe
        | cons x a =>
          injection h2 with hX hRest; subst hX
          exact .inr ⟨a, by simpa using h1, hRest⟩
      · cases d with
        | nil => injection h2 with h2 _; exact absurd h2.symm hNe
        | cons x d =>
          injection h2 with hX hRest; subst hX
          exact .inl ⟨d, h1, hRest⟩
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      rcases splitAlloc (by rintro rfl; cases tail) with ⟨c, eqP, eqMid⟩ | ⟨pre1', hPre1Eq, _⟩
      · obtain ⟨g, hAlloc, hMore⟩ := plan_alloc_then_core_op spec eqP first
        rcases splitTarget (by rintro rfl; rw [spec.notTail] at tail; cases tail) c eqMid with
          ⟨d, eqC, _⟩ | ⟨pre2', hPre2Eq, _⟩
        · have hPreNM : ∀ x ∈ pre1 ++ pre2, isTailCallStep x = false ∧ requiresMaterializedBodies x = false ∧ touches x op = false := by
            intro x hx
            have hX := hAll x hx
            refine ⟨hX.1, hPendNM x (by
              rw [eqP, eqC]
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2))), hX.2⟩
          obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ := hMore pre2 d eqC hPreNM hHas
          have hGrp := CoreHelper.group_list hCore g
          have hOut := planned_keeps n hGrp xs #[] _ _ run (hHasF.stay hGrp (tails_stay n a))
          exact ⟨m_t, fs, hTab, hOpIn, hP, Has.sub_list hOut (fun f hf => List.mem_cons_of_mem _ hf), hCore⟩
        · have hNT := (hAll s (by rw [hPre2Eq]; simp)).1
          rw [tail] at hNT; cases hNT
      · have hNT := (hAll s (by rw [hPre1Eq]; simp)).1
        rw [tail] at hNT; cases hNT
    split at ok
    · next mat =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have hTabB : ClosureTables.tables b = ClosureTables.tables m :=
        (ClosureTables.step s a b second).trans (ClosureTables.persistent _ _ _ first)
      rcases splitAlloc (by rintro rfl; cases mat) with ⟨c, eqP, eqMid⟩ | ⟨pre1', hPre1Eq, eqXs⟩
      · obtain ⟨g, hAlloc, hMore⟩ := plan_alloc_then_core_op spec eqP first
        rcases splitTarget (by rintro rfl; rw [spec.notMat] at mat; cases mat) c eqMid with
          ⟨d, eqC, _⟩ | ⟨pre2', hPre2Eq, eqXs⟩
        · have hPreNM : ∀ x ∈ pre1 ++ pre2, isTailCallStep x = false ∧ requiresMaterializedBodies x = false ∧ touches x op = false := by
            intro x hx
            have hX := hAll x hx
            refine ⟨hX.1, hPendNM x (by
              rw [eqP, eqC]
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2))), hX.2⟩
          obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ := hMore pre2 d eqC hPreNM hHas
          have hGrp := CoreHelper.group_list hCore g
          have hOut := planned_keeps n hGrp xs #[] _ _ run (hHasF.stay hGrp (step s a b second))
          exact ⟨m_t, fs, hTab, hOpIn, hP, Has.sub_list hOut (fun f hf => List.mem_cons_of_mem _ hf), hCore⟩
        · have hAllPend : ∀ x ∈ pending.toList, isTailCallStep x = false ∧ touches x op = false := by
            intro x hx
            rw [eqP] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hAll x (List.mem_append_left _ h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact ⟨rfl, rfl⟩
              · exact hAll x (List.mem_append_right _ (by rw [hPre2Eq]; exact List.mem_append_left _ h3))
          have hS := hAll s (by rw [hPre2Eq]; simp)
          have hAllPre2' : ∀ x ∈ pre2', isTailCallStep x = false ∧ touches x op = false := fun x hx =>
            hAll x (List.mem_append_right _ (by rw [hPre2Eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
          have hHasA := plan_preserves_hasOpCall hAllPend first hHas
          have hSIsCache : s = .cacheSets := step_eq_cacheSets_of_mat hS.1 mat
          subst hSIsCache
          have hHasB := cacheSets_hasOpCall hS.2 a b (transform_ok (by simpa [applyStep] using second)) hHasA
          have hAlloc' := hAlloc.stay (allocateFunction_group g) (step .cacheSets a b second)
          obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
            planned_core_after_alloc_op spec n xs #[] _ _ g pre2' post run (fun _ h => nomatch h)
              hAlloc' (by simpa using eqXs) hAllPre2' hHasB
          exact ⟨m_t, fs, hTab.trans hTabB, hOpIn, hP, hHasF, hCore⟩
      · have hAllPend : ∀ x ∈ pending.toList, isTailCallStep x = false ∧ touches x op = false := fun x hx =>
          hAll x (List.mem_append_left _ (by rw [hPre1Eq]; exact List.mem_append_left _ hx))
        have hS := hAll s (List.mem_append_left _ (by rw [hPre1Eq]; simp))
        have hAllRest : ∀ x ∈ pre1' ++ pre2, isTailCallStep x = false ∧ touches x op = false := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hAll x (List.mem_append_left _ (by rw [hPre1Eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)))
          · exact hAll x (List.mem_append_right _ h2)
        have hHasA := plan_preserves_hasOpCall hAllPend first hHas
        have hSIsCache : s = .cacheSets := step_eq_cacheSets_of_mat hS.1 mat
        subst hSIsCache
        have hHasB := cacheSets_hasOpCall hS.2 a b (transform_ok (by simpa [applyStep] using second)) hHasA
        obtain ⟨m_t, fs, hTab, hOpIn, hP, hHasF, hCore⟩ :=
          ih #[] _ _ pre1' pre2 post run (fun _ h => nomatch h) (by simpa using eqXs) hAllRest hHasB
        exact ⟨m_t, fs, hTab.trans hTabB, hOpIn, hP, hHasF, hCore⟩
    · next _ hNotMatS =>
      have hNM : requiresMaterializedBodies s = false := Bool.eq_false_iff.mpr hNotMatS
      have hPendNM' : ∀ x ∈ (pending.push s).toList, requiresMaterializedBodies x = false := by
        intro x hx
        rw [Array.toList_push] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hPendNM x h1
        · rw [List.mem_singleton.mp h2]; exact hNM
      exact ih _ _ _ pre1 pre2 post ok hPendNM' (by simpa using eq) hAll hHas

/-! ### 4c. Pre-planning preservation (`prepare`, `installFunctions`, `route`, `sourceTailCalls`, `ResidentPanicReport.link`) -/

private theorem installFunctions_preserves_ops {config : ResidentPanicReport.Config}
    {m p : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    (∀ op ∈ m.runtimeOperations, op ∈ p.runtimeOperations) ∧
    ((∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName) →
      ∀ f ∈ p.functions, f.name ≠ ResidentAllocator.rewindName) := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  cases ok
  have hPan := ‹installPanic m = Except.ok _›
  obtain ⟨rfl, _⟩ := output_same ‹_›
  have hPanFacts : (∀ op ∈ m.runtimeOperations, op ∈ (‹Fir.Wasm.Module›).runtimeOperations) ∧
      ((∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName) →
        ∀ f ∈ (‹Fir.Wasm.Module›).functions, f.name ≠ ResidentAllocator.rewindName) := by
    unfold installPanic at hPan
    peel hPan
    all_goals
      cases hPan
      first
      | exact ⟨fun _ h => h, id⟩
      | refine ⟨fun op hOp => ?_, fun hNo f hf => ?_⟩
        · have hBase : ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp) (ins : List Fir.Wasm.Instruction),
              op ∈ st.1 → op ∈ (ins.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).1 := by
            have hStep : ∀ (n : Nat) (x : Fir.Wasm.Instruction), sizeOf x ≤ n →
                ∀ s, op ∈ s.1 → op ∈ (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s x).1 := by
              intro n
              induction n with
              | zero => intro x hSz; cases x <;> simp at hSz
              | succ k ihk =>
                  intro x hSz s hs
                  rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
                  cases x with
                  | call t =>
                      cases t with
                      | runtime rop =>
                          dsimp only
                          split
                          · exact hs
                          · exact Array.mem_push_of_mem _ hs
                      | declaration _ => exact hs
                  | block _ b | loop _ b =>
                      dsimp only
                      have hL : ∀ (ys : List Fir.Wasm.Instruction), (∀ y ∈ ys, sizeOf y ≤ k) →
                          ∀ s', op ∈ s'.1 → op ∈ (ys.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s').1 := by
                        intro ys
                        induction ys with
                        | nil => intro _ s' hs'; exact hs'
                        | cons y ys ihy =>
                            intro hB s' hs'
                            exact ihy (fun z hz => hB z (List.mem_cons_of_mem _ hz)) _
                              (ihk y (hB y List.mem_cons_self) s' hs')
                      exact hL b (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp_all; omega) s hs
                  | ifElse t e =>
                      dsimp only
                      have hL : ∀ (ys : List Fir.Wasm.Instruction), (∀ y ∈ ys, sizeOf y ≤ k) →
                          ∀ s', op ∈ s'.1 → op ∈ (ys.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction s').1 := by
                        intro ys
                        induction ys with
                        | nil => intro _ s' hs'; exact hs'
                        | cons y ys ihy =>
                            intro hB s' hs'
                            exact ihy (fun z hz => hB z (List.mem_cons_of_mem _ hz)) _
                              (ihk y (hB y List.mem_cons_self) s' hs')
                      exact hL e (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp_all; omega) _
                        (hL t (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp_all; omega) s hs)
                  | _ => exact hs
            intro st ins
            induction ins generalizing st with
            | nil => exact id
            | cons i rest ih =>
                intro hMem
                exact ih _ (hStep (sizeOf i) i (Nat.le_refl _) st hMem)
          change op ∈ Fir.Wasm.collectRuntimeOpsFrom m.runtimeOperations #[ResidentPanicReport.panicFunction]
          unfold Fir.Wasm.collectRuntimeOpsFrom
          dsimp only
          rw [← Array.foldl_toList]
          have hArr : (#[ResidentPanicReport.panicFunction] : Array Function).toList =
              [ResidentPanicReport.panicFunction] := rfl
          rw [hArr, List.foldl_cons, List.foldl_nil]
          exact hBase _ _ hOp
        · rcases Array.mem_push.mp hf with hOld | rfl
          · exact hNo f hOld
          · show ResidentPanicReport.panicFunction.name ≠ ResidentAllocator.rewindName; decide
  refine ⟨hPanFacts.1, fun hNo f hf => ?_⟩
  rcases Array.mem_append.mp hf with hOld | hAdded
  · exact hPanFacts.2 hNo f hOld
  · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAdded
    rcases hAdded with rfl | rfl
    · show ResidentPanicReport.appendName ≠ ResidentAllocator.rewindName; decide
    · show ResidentPanicReport.resetName ≠ ResidentAllocator.rewindName; decide

private theorem foldl_mkNum_ne_str (xs : List Nat) :
    ∀ (base p : Name) (k : Nat) (s : String),
      xs.foldl Name.mkNum (Name.mkNum base k) ≠ Name.str p s := by
  induction xs with
  | nil => intro _ _ _ _ h; cases h
  | cons x xs ih => intro base p k s; exact ih (Name.mkNum base k) p x s

private theorem evaluateName_ne_rewind (n : Name) :
    CachedExport.evaluateName n ≠ ResidentAllocator.rewindName := by
  intro h
  simp only [CachedExport.evaluateName, HAppend.hAppend, Append.append, Name.append] at h
  have hEval : (`_fir_evaluate).hasMacroScopes = false := rfl
  cases hm : n.hasMacroScopes with
  | false =>
    simp only [hm, hEval, ResidentAllocator.rewindName, Name.appendCore] at h
    injection h with _ hStr
    exact absurd hStr (by decide)
  | true =>
    simp only [hm, hEval, Lean.MacroScopesView.review] at h
    generalize Lean.extractMacroScopes n = v at h
    cases hs : v.scopes with
    | nil =>
      simp only [hs, ResidentAllocator.rewindName, Name.appendCore] at h
      injection h with _ hStr
      exact absurd hStr (by decide)
    | cons head tail =>
      simp only [hs, ResidentAllocator.rewindName] at h
      exact foldl_mkNum_ne_str tail _ .anonymous head "fir_heap_rewind" h

private theorem route_preserves_ops_and_noRewind {m out : Fir.Wasm.Module} {exports : Array Name}
    (ok : CachedExport.route m exports = .ok out) :
    out.runtimeOperations = m.runtimeOperations ∧
    (∀ f ∈ m.functions, ∃ g ∈ out.functions, g.body = f.body) ∧
    ((∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName) →
      ∀ f ∈ out.functions, f.name ≠ ResidentAllocator.rewindName) := by
  unfold CachedExport.route at ok
  rw [← Array.foldlM_toList] at ok
  generalize exports.toList = names at ok
  induction names generalizing m with
  | nil => cases ok; exact ⟨rfl, fun f hf => ⟨f, hf, rfl⟩, id⟩
  | cons n ns ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    have hOne : mid.runtimeOperations = m.runtimeOperations ∧
        (∀ f ∈ m.functions, ∃ g ∈ mid.functions, g.body = f.body) ∧
        ((∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName) →
          ∀ f ∈ mid.functions, f.name ≠ ResidentAllocator.rewindName) := by
      unfold routeOne at h1
      peel h1
      all_goals
        cases h1
        first
        | exact ⟨rfl, fun f hf => ⟨f, hf, rfl⟩, id⟩
        | (have hFindIdx := ‹Array.findIdx? (fun x => x.name == n) m.functions = some _›
           have hIdxLt := (Array.findIdx?_eq_some_iff_getElem.mp hFindIdx).1
           refine ⟨rfl, fun f hf => ?_, fun hNo f hf => ?_⟩
           · obtain ⟨j, hjLt, rfl⟩ := Array.mem_iff_getElem.mp hf
             by_cases hEqIdx : Array.findIdx? (fun x => x.name == n) m.functions = some j
             · rw [hFindIdx, Option.some.injEq] at hEqIdx
               subst hEqIdx
               refine ⟨_, Array.mem_push_self, ?_⟩
               dsimp only
               rw [getElem!_pos m.functions _ hIdxLt]
             · have hNe : j ≠ _ := fun hEq => hEqIdx (hEq ▸ hFindIdx)
               refine ⟨m.functions[j], Array.mem_push_of_mem _ (Array.mem_of_getElem? (i := j) ?_), rfl⟩
               rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hNe),
                 Array.getElem?_eq_getElem hjLt]
           · rcases Array.mem_push.mp hf with hSet | rfl
             · rcases Array.mem_or_eq_of_mem_setIfInBounds hSet with hOld | rfl
               · exact hNo f hOld
               · have hMemIdx := Array.getElem_mem hIdxLt
                 rw [← getElem!_pos m.functions _ hIdxLt] at hMemIdx
                 dsimp only
                 exact hNo _ hMemIdx
             · dsimp only
               intro hEq
               unfold freshEvaluator at hEq
               dsimp only at hEq
               split at hEq
               · exact evaluateName_ne_rewind n hEq
               · cases hEq)
    obtain ⟨hR2, hB2, hN2⟩ := ih h2
    refine ⟨hR2.trans hOne.1, fun f hf => ?_, fun hNo => hN2 (hOne.2.2 hNo)⟩
    obtain ⟨g, hg, hGB⟩ := hOne.2.1 f hf
    obtain ⟨k, hk, hKB⟩ := hB2 g hg
    exact ⟨k, hk, hKB.trans hGB⟩

private theorem prepare_noRewind (m : Fir.Wasm.Module) :
    ∀ f ∈ (BinaryNames.prepare m).functions, f.name ≠ ResidentAllocator.rewindName := by
  intro f hf
  have hMem : f.name ∈ (BinaryNames.prepare m).functions.toList.map Function.name :=
    List.mem_map.mpr ⟨f, by simpa using hf, rfl⟩
  rw [BinaryNames.prepare_definitions] at hMem
  obtain ⟨n, _, eq⟩ := List.mem_map.mp hMem
  rw [← eq]
  exact (CompiledDecode.binaryName_ne_replaced n).1

private theorem prepare_op_mem {m : Fir.Wasm.Module} {op : RuntimeOp}
    (hFix : ∀ r, operation r op = op) (hMem : op ∈ m.runtimeOperations) :
    op ∈ (BinaryNames.prepare m).runtimeOperations := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact hMem
  · unfold rewrite
    dsimp only
    rw [← hFix _]
    exact Array.mem_map_of_mem hMem

private theorem prepare_partialApply_mem {m : Fir.Wasm.Module}
    {fn : Name} {arity fixed : Nat} {fields : Array AbiKind} {result : AbiKind}
    (hMem : .partialApply fn arity fixed fields result ∈ m.runtimeOperations) :
    .partialApply (BinaryNames.reference m fn) arity fixed fields result ∈
      (BinaryNames.prepare m).runtimeOperations := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · rename_i empty
    have same := table_reference m fn
    rw [Std.HashMap.getElem?_of_isEmpty (Bool.and_eq_true _ _ |>.mp empty).1] at same
    exact same ▸ hMem
  · unfold rewrite
    dsimp only
    rw [← table_reference m fn]
    exact Array.mem_map_of_mem hMem

private theorem compileBinaryArtifact_decomp {program : Fir.LeanIR.ImpureProgram}
    {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    let m := BinaryNames.prepare art.source
    let policy := ResidentLinker.closedApplicationAvailablePolicy m (entries.map Fir.Wasm.Symbol.binaryName)
    ∃ d, ResidentPanicReport.link { capacity := Fir.Compiler.Contract.floorReportBytes } policy m = .ok (art.linked, d) := by
  unfold Fir.Compiler.Contract.compileBinaryArtifact at ok
  obtain ⟨src, _, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨⟨linked, d⟩, link, ok⟩ := bind_ok ok
  have hShape : art.linked = linked ∧ art.source = src := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    exact ⟨rfl, rfl⟩
  rw [hShape.1, hShape.2]
  exact ⟨d, mapError_ok link⟩

open private validateInput from Fir.Wasm.Emit.ResidentPanicReport in
private theorem link_extract_planned_with_op {op : RuntimeOp}
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hNoRew : ∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName)
    (hNotDec : ∀ a c o, op ≠ .dec a c o)
    (hNotCache : ∀ n k, op ≠ .cacheSet n k)
    (hOpIn : op ∈ m.runtimeOperations)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ (s x : Fir.Wasm.Module),
      ClosureTables.tables s = ClosureTables.tables m ∧
      HasOpCall op s ∧
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x ∧
      (∀ fs : List Function, Has x.functions fs →
        (∀ f ∈ fs, Still f.body) → (∀ f ∈ fs, Free f.name) → Kept out.functions fs) := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have hMValid : Fir.Wasm.validateModule m = .ok () := by
    unfold ResidentPanicReport.installFunctions validateInput at first
    obtain ⟨_, hV, _⟩ := bind_ok first
    exact mapError_ok hV
  have ⟨hPOps, hPNoRew⟩ := installFunctions_preserves_ops hMValid first
  have hOpP : op ∈ p.runtimeOperations := hPOps op hOpIn
  have hPNoRew' := hPNoRew hNoRew
  have linked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l :=
    mapError_ok linked
  unfold ResidentLinker.linkModule at linked'
  rw [once] at linked'
  simp only [Bool.false_eq_true, ↓reduceIte] at linked'
  obtain ⟨_, _, linked'⟩ := bind_ok linked'
  cases hPValid : Fir.Wasm.validateModule p with
  | error _ => rw [hPValid] at linked'; cases linked'
  | ok _ =>
    rw [hPValid] at linked'; dsimp only at linked'
    have hPBody : ∃ f ∈ p.functions, CallsRuntime op f.body :=
      callsRuntime_of_collectRuntimeOps (by
        rcases (validateModule_runtimeOps_cover hPValid).2 op hOpP with hCol | hDC
        · exact hCol
        · cases op with
          | cacheSet n k => exact absurd rfl (hNotCache n k)
          | _ => simp [Fir.Wasm.isDeclaredInitializerCacheSet] at hDC)
    have hBuild : ∀ routed s : Fir.Wasm.Module,
        ClosureTables.tables routed = ClosureTables.tables p →
        routed.runtimeOperations = p.runtimeOperations →
        (∀ f ∈ p.functions, ∃ g ∈ routed.functions, g.body = f.body) →
        (∀ f ∈ routed.functions, f.name ≠ ResidentAllocator.rewindName) →
        sourceTailCalls policy.steps (if policy.steps.contains .releases then
          ResidentRelease.specializeCheckedDecrements { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }
          else { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }) = .ok s →
        Fir.Wasm.validateModule s = .ok () →
        ClosureTables.tables s = ClosureTables.tables m ∧ HasOpCall op s := by
      intro routed s hRouteTab hRouteOps hRouteBod hRouteNoRew hTails hSValid
      have hTabS : ClosureTables.tables s = ClosureTables.tables m := by
        refine (ClosureTables.sourceTails hTails).trans ((Eq.trans ?_ hRouteTab).trans
          (ClosureTables.installFunctions first))
        split <;> rfl
      have hSNoRew : ∀ f ∈ s.functions, f.name ≠ ResidentAllocator.rewindName := by
        have hPreNoRew : ∀ f ∈ (if policy.steps.contains .releases then
            ResidentRelease.specializeCheckedDecrements { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }
            else { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }).functions,
            f.name ≠ ResidentAllocator.rewindName := by
          intro f hf
          split at hf
          · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
            obtain ⟨h, hh, rfl⟩ := Array.mem_map.mp hg
            have hSame := refine_same (availableCallSiteRewrites policy.steps routed) h
            simpa [ResidentRelease.specializeCheckedDecrementFunction, hSame.name] using hRouteNoRew h hh
          · obtain ⟨h, hh, rfl⟩ := Array.mem_map.mp hf
            have hSame := refine_same (availableCallSiteRewrites policy.steps routed) h
            simpa [hSame.name] using hRouteNoRew h hh
        rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl
        · exact hPreNoRew
        · intro f hf
          obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
          have hTN : (TailCall.rewriteFunction g).1.name = g.name := by
            unfold TailCall.rewriteFunction; split <;> rfl
          rw [hTN]; exact hPreNoRew g hg
      have hOpS : op ∈ s.runtimeOperations := by
        have hTailOps : s.runtimeOperations = (if policy.steps.contains .releases then
            ResidentRelease.specializeCheckedDecrements { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }
            else { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }).runtimeOperations := by
          rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl <;> rfl
        rw [hTailOps]
        split
        · obtain ⟨pf, hpf, hC⟩ := hPBody
          obtain ⟨rf, hrf, hRFB⟩ := hRouteBod pf hpf
          have hRefSame := refine_same (availableCallSiteRewrites policy.steps routed) rf
          have hRefHas : HasOpCall op { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) } :=
            ⟨hRouteOps ▸ hOpP, _, Array.mem_map_of_mem hrf,
              by rw [hRefSame.name]; exact hRouteNoRew rf hrf,
              by rw [hRefSame.body, hRFB]; exact hC⟩
          exact (specializeCheckedDecrements_hasOpCall hNotDec hRefHas).1
        · exact hRouteOps ▸ hOpP
      obtain ⟨f, hf, hC⟩ := callsRuntime_of_collectRuntimeOps (by
        rcases (validateModule_runtimeOps_cover hSValid).2 op hOpS with hCol | hDC
        · exact hCol
        · cases op with
          | cacheSet n k => exact absurd rfl (hNotCache n k)
          | _ => simp [Fir.Wasm.isDeclaredInitializerCacheSet] at hDC)
      exact ⟨hTabS, hOpS, f, hf, hSNoRew f hf, hC⟩
    cases pub : policy.publicExports with
    | none =>
      simp only [pub, Option.map_none] at linked'
      obtain ⟨z1, h, linked'⟩ := bind_ok linked'; cases h
      obtain ⟨_, _, linked'⟩ := bind_ok linked'
      obtain ⟨s, tails, linked'⟩ := bind_ok linked'
      cases hSV : Fir.Wasm.validateModule s with
      | error _ => rw [hSV] at linked'; cases linked'
      | ok _ =>
        rw [hSV] at linked'; dsimp only at linked'
        obtain ⟨x, hPlan, linked'⟩ := bind_ok linked'
        obtain ⟨y, h, linked'⟩ := bind_ok linked'
        rw [← Except.ok.inj h] at linked'
        obtain ⟨_, _, linked'⟩ := bind_ok linked'
        cases linked'
        obtain ⟨hTabS, hHasS⟩ := hBuild p s rfl rfl (fun f hf => ⟨f, hf, rfl⟩) hPNoRew' tails hSV
        exact ⟨s, l, hTabS, hHasS, hPlan, fun fs hHas _ hFree =>
          kept_post_link_free (.of_has hHas) hFree last⟩
    | some exports =>
      simp only [pub, Option.map_some] at linked'
      obtain ⟨routed, hRoute, linked'⟩ := bind_ok linked'
      obtain ⟨_, _, linked'⟩ := bind_ok linked'
      obtain ⟨s, tails, linked'⟩ := bind_ok linked'
      cases hSV : Fir.Wasm.validateModule s with
      | error _ => rw [hSV] at linked'; cases linked'
      | ok _ =>
        rw [hSV] at linked'; dsimp only at linked'
        obtain ⟨x, hPlan, linked'⟩ := bind_ok linked'
        obtain ⟨y, pruned, linked'⟩ := bind_ok linked'
        obtain ⟨_, _, linked'⟩ := bind_ok linked'
        cases linked'
        have hR := mapError_ok hRoute
        obtain ⟨hROps, hRBod, hRNoRew⟩ := route_preserves_ops_and_noRewind hR
        obtain ⟨hTabS, hHasS⟩ := hBuild routed s (ClosureTables.route hR) hROps hRBod (hRNoRew hPNoRew') tails hSV
        exact ⟨s, x, hTabS, hHasS, hPlan, fun fs hHas hStill hFree =>
          kept_post_link_free (kept_prune_still hHas hStill (transform_ok pruned)) hFree last⟩

private theorem link_pure_ships_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : PureStepSpec target P)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hNoRew : ∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName)
    (hNotDec : ∀ a c o, op ≠ .dec a c o)
    (hNotCache : ∀ n k, op ≠ .cacheSet n k)
    (hOpIn : op ∈ m.runtimeOperations)
    {pre post : List ResidentLinker.Step}
    (hSplit : policy.steps.toList = pre ++ target :: post)
    (hPres : ∀ s ∈ pre, isTailCallStep s = false ∧ touches s op = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
      op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Kept out.functions fs := by
  obtain ⟨s, x, hTabS, hHasS, hPlan, hKeep⟩ :=
    link_extract_planned_with_op once hNoRew hNotDec hNotCache hOpIn ok
  obtain ⟨m_t, fs, hTab, hOpInT, hP, hHasF, hPure⟩ :=
    planned_pure_ships_op spec _ _ #[] s x pre post hPlan (fun _ h => nomatch h) (by simpa using hSplit) hPres hHasS
  exact ⟨m_t, fs, hTab.trans hTabS, hOpInT, hP,
    hKeep fs hHasF (fun f hf => (hPure f hf).still) (fun f hf => (hPure f hf).free)⟩

private theorem link_core_ships_op {op : RuntimeOp} {target : ResidentLinker.Step}
    {P : Fir.Wasm.Module → List Function → Prop} (spec : CoreStepSpec target P)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hNoRew : ∀ f ∈ m.functions, f.name ≠ ResidentAllocator.rewindName)
    (hNotDec : ∀ a c o, op ≠ .dec a c o)
    (hNotCache : ∀ n k, op ≠ .cacheSet n k)
    (hOpIn : op ∈ m.runtimeOperations)
    {pre1 pre2 post : List ResidentLinker.Step}
    (hSplit : policy.steps.toList = pre1 ++ .allocator :: (pre2 ++ target :: post))
    (hPres : ∀ s ∈ pre1 ++ pre2, isTailCallStep s = false ∧ touches s op = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ m_t fs, ClosureTables.tables m_t = ClosureTables.tables m ∧
      op ∈ m_t.runtimeOperations ∧ P m_t fs ∧ Kept out.functions fs := by
  obtain ⟨s, x, hTabS, hHasS, hPlan, hKeep⟩ :=
    link_extract_planned_with_op once hNoRew hNotDec hNotCache hOpIn ok
  obtain ⟨m_t, fs, hTab, hOpInT, hP, hHasF, hCore⟩ :=
    planned_core_ships_op spec _ _ #[] s x pre1 pre2 post hPlan (fun _ h => nomatch h) (by simpa using hSplit) hPres hHasS
  exact ⟨m_t, fs, hTab.trans hTabS, hOpInT, hP,
    hKeep fs hHasF (fun f hf => (hCore f hf).still) (fun f hf => (hCore f hf).free)⟩

/-! ## 5. Step-level installer specs (`PureStepSpec` / `CoreStepSpec`) for all 12 core families -/

private theorem forIn_push_has_all {ε α : Type} (e : α → ε) (fnOf : α → Function) (nameOf : α → Name)
    (bs : Array α) (init out : Array Function)
    (ok : forIn bs init (fun b fns => (do
      if fns.any (·.name == nameOf b) then throw (e b)
      pure (ForInStep.yield (fns.push (fnOf b))) : Except ε _)) = .ok out) :
    (∀ f ∈ init, f ∈ out) ∧ (∀ b ∈ bs, fnOf b ∈ out) := by
  rw [← Array.toArray_toList (xs := bs), List.forIn_toArray] at ok
  have hList : ∀ (xs : List α) (a c : Array Function),
      forIn xs a (fun b fns => (do
        if fns.any (·.name == nameOf b) then throw (e b)
        pure (ForInStep.yield (fns.push (fnOf b))) : Except ε _)) = .ok c →
      (∀ f ∈ a, f ∈ c) ∧ (∀ b ∈ xs, fnOf b ∈ c) := by
    intro xs
    induction xs with
    | nil => intro a c h; cases h; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
    | cons b xs ih =>
      intro a c h
      rw [List.forIn_cons] at h
      obtain ⟨r, h1, h2⟩ := bind_ok h
      split at h1
      · cases h1
      · cases h1
        obtain ⟨hMono, hRest⟩ := ih (a.push (fnOf b)) c h2
        exact ⟨fun f hf => hMono f (Array.mem_push_of_mem _ hf), fun b' hb' => by
          rcases List.mem_cons.mp hb' with rfl | hR
          · exact hMono _ Array.mem_push_self
          · exact hRest b' hR⟩
  obtain ⟨h1, h2⟩ := hList bs.toList init out ok
  exact ⟨h1, fun b hb => h2 b (Array.mem_toList_iff.mpr hb)⟩

private theorem mem_zipIdx_exists {α : Type} {xs : Array α} {x : α} (h : x ∈ xs) :
    ∃ idx, (x, idx) ∈ xs.toList.zipIdx.toArray := by
  obtain ⟨i, hLt, rfl⟩ := Array.mem_iff_getElem.mp h
  refine ⟨i, Array.mem_toList_iff.mp ?_⟩
  refine List.mem_iff_getElem.mpr ⟨i, by simp [hLt], by simp⟩

private theorem foldlM_install_has_all {ε α : Type} (fnOf : α → Function)
    {φ : Array Function → α → Except ε (Array Function)}
    (hStep : ∀ a x b, φ a x = .ok b → (∀ f ∈ a, f ∈ b) ∧ fnOf x ∈ b)
    {xs : Array α} {init out : Array Function} (ok : xs.foldlM φ init = .ok out) :
    ∀ x ∈ xs, fnOf x ∈ out := by
  rw [← Array.foldlM_toList] at ok
  have hList : ∀ (as : List α) (a c : Array Function),
      as.foldlM φ a = .ok c → (∀ f ∈ a, f ∈ c) ∧ (∀ x ∈ as, fnOf x ∈ c) := by
    intro as
    induction as with
    | nil => intro a c h; cases h; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
    | cons x as ih =>
      intro a c h
      rw [List.foldlM_cons] at h
      obtain ⟨mid, h1, h2⟩ := bind_ok h
      obtain ⟨hMono1, hIn1⟩ := hStep a x mid h1
      obtain ⟨hMono2, hRest⟩ := ih mid c h2
      exact ⟨fun f hf => hMono2 f (hMono1 f hf), fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hR
        · exact hMono2 _ hIn1
        · exact hRest y hR⟩
  intro x hx
  exact (hList xs.toList init out ok).2 x (Array.mem_toList_iff.mpr hx)

section RuntimeSpecs
open private internalizeOperation internalizeOperationUnchecked
  internalizeOperationWithCallSiteRewrites internalizeOperationsUnchecked
  rewriteRuntimeInstructionBatch
  validateInput validateOutput readProjectionFunction RuntimeBinding RuntimeBinding.operation
  RuntimeBinding.name RuntimeBinding.function
  from Fir.Wasm.Emit.ResidentRuntime

private theorem internalizeOperationUnchecked_has {op : RuntimeOp} {name : Name} {fn : Function}
    (m : Fir.Wasm.Module) :
    Post (fun out => fn ∈ out.functions) (internalizeOperationUnchecked op name fn m) := by
  unfold internalizeOperationUnchecked
  step_post
  all_goals
    first
    | exact Array.mem_push_self
    | (have hFind := ‹Array.find? _ _ = some _›
       have hEq : _ = fn := beq_iff_eq.mp ‹_›
       rw [← hEq]
       exact Array.mem_of_find?_eq_some hFind)

/-- Step `.getTag` installs `ResidentRuntime.getTagFunction`. -/
theorem getTag_spec : PureStepSpec .getTag (fun _ fs => fs = [ResidentRuntime.getTagFunction]) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ResidentRuntime.getTagFunction ∈ o.functions)
        (ResidentRuntime.internalizeGetTag m false) := by
      unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
        validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      step_post
      exact internalizeOperationUnchecked_has _ _ ‹_›
    have hIn := hP out (transform_ok (by simpa [applyStep] using ok))
    exact ⟨[ResidentRuntime.getTagFunction], rfl, has_singleton hIn, fun f hf => by
      rw [List.mem_singleton.mp hf]; exact getTagFunction_pure⟩

/-- Step `.isShared` installs `ResidentRuntime.isSharedFunction`. -/
theorem isShared_spec : PureStepSpec .isShared (fun _ fs => fs = [ResidentRuntime.isSharedFunction]) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ResidentRuntime.isSharedFunction ∈ o.functions)
        (ResidentRuntime.internalizeIsShared m false) := by
      unfold ResidentRuntime.internalizeIsShared internalizeOperation validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      step_post
      exact internalizeOperationUnchecked_has _ _ ‹_›
    have hIn := hP out (transform_ok (by simpa [applyStep] using ok))
    exact ⟨[ResidentRuntime.isSharedFunction], rfl, has_singleton hIn, fun f hf => by
      rw [List.mem_singleton.mp hf]; exact isSharedFunction_pure⟩

private theorem runtime_init_map_inv (fns : Array Function) (cap : Nat) (x : Name) (f : Function)
    (hx : (fns.foldl (init := Std.HashMap.emptyWithCapacity cap)
      (fun byName fn => byName.insert fn.name fn)).get? x = some f) : f ∈ fns := by
  rw [← Array.foldl_toList] at hx
  have hF : ∀ (as : List Function) (acc : Std.HashMap Name Function),
      (∀ y g, acc.get? y = some g → g ∈ fns) →
      (∀ fn ∈ as, fn ∈ fns) →
      ∀ y g, (as.foldl (fun byName fn => byName.insert fn.name fn) acc).get? y = some g →
        g ∈ fns := by
    intro as
    induction as with
    | nil => intro _ hAcc _ y g hy; exact hAcc y g hy
    | cons fn rest ih =>
      intro acc hAcc hSub y g hy
      rw [List.foldl_cons] at hy
      apply ih _ _ (fun h hh => hSub h (List.mem_cons_of_mem _ hh)) y g hy
      intro z k hz
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hz
      split at hz
      · cases hz; exact hSub fn (List.mem_cons_self ..)
      · exact hAcc z k (by simpa [Std.HashMap.get?_eq_getElem?] using hz)
  exact hF fns.toList _ (fun _ _ h => by simp at h) (fun fn hfn => Array.mem_toList_iff.mp hfn) x f hx

private theorem runtime_forIn_bindings_inv :
    ∀ (xs : List RuntimeBinding)
      (st st' : Array Function × Std.HashMap Name Function × Array Function),
      (∀ x f, st.2.1.get? x = some f → f ∈ st.1) →
      forIn xs st (fun binding s => (
        match s.2.1.get? (RuntimeBinding.name binding) with
        | none => pure (ForInStep.yield
            (s.1.push (RuntimeBinding.function binding),
             s.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
             s.2.2.push (RuntimeBinding.function binding)))
        | some existing =>
            if existing == RuntimeBinding.function binding then pure (ForInStep.yield s)
            else throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
        : Except ResidentRuntime.LinkError _)) = Except.ok st' →
      (∀ f ∈ st.1, f ∈ st'.1) ∧ (∀ b ∈ xs, RuntimeBinding.function b ∈ st'.1)
  | [], st, st', _, h => by cases h; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
  | b :: xs, st, st', hMap, h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := bind_ok h
    cases hGet : st.2.1.get? (RuntimeBinding.name b) with
    | none =>
      simp only [hGet] at h1; cases h1
      have hInv' : ∀ x f, (st.2.1.insert (RuntimeBinding.name b) (RuntimeBinding.function b)).get? x = some f →
          f ∈ st.1.push (RuntimeBinding.function b) := by
        intro x f hx
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hx
        split at hx
        · cases hx; exact Array.mem_push_self
        · exact Array.mem_push_of_mem _ (hMap x f (by simpa [Std.HashMap.get?_eq_getElem?] using hx))
      obtain ⟨hMono, hRest⟩ := runtime_forIn_bindings_inv xs _ st' hInv' h2
      exact ⟨fun f hf => hMono f (Array.mem_push_of_mem _ hf), fun b' hb' => by
        rcases List.mem_cons.mp hb' with rfl | hR
        · exact hMono _ Array.mem_push_self
        · exact hRest b' hR⟩
    | some existing =>
      simp only [hGet] at h1
      split at h1
      · next hEqB =>
        cases h1
        have hEq : existing = RuntimeBinding.function b := beq_iff_eq.mp hEqB
        obtain ⟨hMono, hRest⟩ := runtime_forIn_bindings_inv xs st st' hMap h2
        exact ⟨hMono, fun b' hb' => by
          rcases List.mem_cons.mp hb' with rfl | hR
          · exact hMono _ (hEq ▸ hMap _ _ hGet)
          · exact hRest b' hR⟩
      · cases h1

private theorem runtime_forIn_bindings_array_inv (bs : Array RuntimeBinding)
    (st st' : Array Function × Std.HashMap Name Function × Array Function)
    (hMap : ∀ x f, st.2.1.get? x = some f → f ∈ st.1)
    (hLoop : forIn bs st (fun binding s => (
      match s.2.1.get? (RuntimeBinding.name binding) with
      | none => pure (ForInStep.yield
          (s.1.push (RuntimeBinding.function binding),
           s.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
           s.2.2.push (RuntimeBinding.function binding)))
      | some existing =>
          if existing == RuntimeBinding.function binding then pure (ForInStep.yield s)
          else throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
      : Except ResidentRuntime.LinkError _)) = Except.ok st') :
    ∀ b ∈ bs, RuntimeBinding.function b ∈ st'.1 := by
  rw [← Array.toArray_toList (xs := bs), List.forIn_toArray] at hLoop
  intro b hb
  exact (runtime_forIn_bindings_inv bs.toList st st' hMap hLoop).2 b (Array.mem_toList_iff.mpr hb)

private theorem internalizeOperationsUnchecked_has_all {bs : Array RuntimeBinding}
    (m : Fir.Wasm.Module) :
    Post (fun out => ∀ b ∈ bs, RuntimeBinding.function b ∈ out.functions)
      (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun hE => .pure fun b hb => by
    rw [Array.isEmpty_iff.mp hE] at hb; simp at hb) (fun _ => ?_)
  step_post
  all_goals
    exact runtime_forIn_bindings_array_inv bs _ _ (runtime_init_map_inv _ _)
      ‹forIn bs (_ : Array Function × Std.HashMap Name Function × Array Function) _ = Except.ok _›

/-- Step `.readProjections` installs `readProjectionFunction op` for every supported read projection. -/
theorem readProjections_spec :
    PureStepSpec .readProjections (fun m fs =>
      ∀ op ∈ m.runtimeOperations, ResidentRuntime.supportsReadProjection op = true →
        ∃ f ∈ fs, readProjectionFunction op = .ok f) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (∀ op ∈ m.runtimeOperations, ResidentRuntime.supportsReadProjection op = true →
          ∃ f ∈ fs, readProjectionFunction op = .ok f) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f)
        (ResidentRuntime.internalizeReadProjections m false) := by
      unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      step_post
      have hMapM := ‹(m.runtimeOperations.filter ResidentRuntime.supportsReadProjection).mapM _ = Except.ok _›
      have hAllIn := internalizeOperationsUnchecked_has_all m _ ‹_›
      let bs := ‹Array RuntimeBinding›
      refine ⟨(bs.map RuntimeBinding.function).toList, ?_, ?_, ?_⟩
      · intro op hOp hSupp
        obtain ⟨b, hb, hOk⟩ := mapM_image hMapM op (Array.mem_filter.mpr ⟨hOp, hSupp⟩)
        have hF : readProjectionFunction op = .ok (RuntimeBinding.function b) :=
          post_of (P := fun b' => readProjectionFunction op = .ok (RuntimeBinding.function b')) hOk
            (by step_post; exact ‹readProjectionFunction op = .ok _›)
        exact ⟨_, Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb), hF⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        exact ⟨_, hAllIn b hb, .refl _⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        obtain ⟨op, _, hOk⟩ := array_mapM_mem_local hMapM b hb
        have hF : readProjectionFunction op = .ok (RuntimeBinding.function b) :=
          post_of (P := fun b' => readProjectionFunction op = .ok (RuntimeBinding.function b')) hOk
            (by step_post; exact ‹readProjectionFunction op = .ok _›)
        exact readProjectionFunction_pure hF
    exact hP out (transform_ok (by simpa [applyStep] using ok))

end RuntimeSpecs

section MutationSpecs
open private internalizeBindings Binding Binding.name Binding.function from Fir.Wasm.Emit.ResidentMutation

private theorem internalizeBindings_has_all (bs : Array Binding) (m : Fir.Wasm.Module) :
    Post (fun out => ∀ b ∈ bs, Binding.function b ∈ out.functions) (internalizeBindings bs m) := by
  unfold internalizeBindings
  step_post
  exact (forIn_push_has_all (fun b => ResidentMutation.LinkError.reservedDeclaration (Binding.name b))
    Binding.function Binding.name bs _ _ ‹_›).2

/-- Step `.setters` installs `ResidentMutation.setterFunction` for every setter op. -/
theorem setters_spec :
    PureStepSpec .setters (fun m fs =>
      ∀ op ∈ m.runtimeOperations, ResidentMutation.isSetter op = true →
        ∃ ordinal f, f ∈ fs ∧ ResidentMutation.setterFunction ordinal op = .ok f) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (∀ op ∈ m.runtimeOperations, ResidentMutation.isSetter op = true →
          ∃ ordinal f, f ∈ fs ∧ ResidentMutation.setterFunction ordinal op = .ok f) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f)
        (ResidentMutation.internalizeSetters m false) := by
      unfold ResidentMutation.internalizeSetters
      simp only [Bool.false_eq_true, ite_false]
      step_post
      have hMapM := ‹(m.runtimeOperations.filter ResidentMutation.isSetter).toList.zipIdx.toArray.mapM _ = Except.ok _›
      have hAll := internalizeBindings_has_all _ m _ ‹_›
      refine ⟨((‹Array Binding›).map Binding.function).toList, ?_, ?_, ?_⟩
      · intro op hOp hSet
        obtain ⟨ord, hZip⟩ := mem_zipIdx_exists (Array.mem_filter.mpr ⟨hOp, hSet⟩)
        obtain ⟨b, hb, hOk⟩ := mapM_image hMapM (op, ord) hZip
        have hF : ResidentMutation.setterFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentMutation.setterFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentMutation.setterFunction ord op = .ok _›)
        exact ⟨ord, _, Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb), hF⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        exact ⟨_, hAll b hb, .refl _⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        obtain ⟨⟨op, ord⟩, _, hOk⟩ := array_mapM_mem_local hMapM b hb
        have hF : ResidentMutation.setterFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentMutation.setterFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentMutation.setterFunction ord op = .ok _›)
        exact setterFunction_pure hF
    exact hP out (transform_ok (by simpa [applyStep] using ok))

/-- Step `.tagSetters` installs `ResidentMutation.tagSetterFunction` for every `.setTag` op. -/
theorem tagSetters_spec :
    PureStepSpec .tagSetters (fun m fs =>
      ∀ op ∈ m.runtimeOperations, ResidentMutation.isTagSetter op = true →
        ∃ ordinal f, f ∈ fs ∧ ResidentMutation.tagSetterFunction ordinal op = .ok f) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (∀ op ∈ m.runtimeOperations, ResidentMutation.isTagSetter op = true →
          ∃ ordinal f, f ∈ fs ∧ ResidentMutation.tagSetterFunction ordinal op = .ok f) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f)
        (ResidentMutation.internalizeTagSetters m false) := by
      unfold ResidentMutation.internalizeTagSetters
      simp only [Bool.false_eq_true, ite_false]
      step_post
      have hMapM := ‹(m.runtimeOperations.filter ResidentMutation.isTagSetter).toList.zipIdx.toArray.mapM _ = Except.ok _›
      have hAll := internalizeBindings_has_all _ m _ ‹_›
      refine ⟨((‹Array Binding›).map Binding.function).toList, ?_, ?_, ?_⟩
      · intro op hOp hTag
        obtain ⟨ord, hZip⟩ := mem_zipIdx_exists (Array.mem_filter.mpr ⟨hOp, hTag⟩)
        obtain ⟨b, hb, hOk⟩ := mapM_image hMapM (op, ord) hZip
        have hF : ResidentMutation.tagSetterFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentMutation.tagSetterFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentMutation.tagSetterFunction ord op = .ok _›)
        exact ⟨ord, _, Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb), hF⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        exact ⟨_, hAll b hb, .refl _⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        obtain ⟨⟨op, ord⟩, _, hOk⟩ := array_mapM_mem_local hMapM b hb
        have hF : ResidentMutation.tagSetterFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentMutation.tagSetterFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentMutation.tagSetterFunction ord op = .ok _›)
        exact tagSetterFunction_pure hF
    exact hP out (transform_ok (by simpa [applyStep] using ok))

end MutationSpecs

section RCSpecs
open private incrementOnceFunction rewriteInstruction Binding Binding.name Binding.function
  from Fir.Wasm.Emit.ResidentReferenceCount

/-- Step `.increments` always installs `incrementOnceFunction` AND `incrementFunction` for every `.inc` op. -/
theorem increments_spec :
    PureStepSpec .increments (fun m fs =>
      incrementOnceFunction ∈ fs ∧
      ∀ amount check, .inc amount check ∈ m.runtimeOperations →
        ∃ ordinal f, f ∈ fs ∧ ResidentReferenceCount.incrementFunction ordinal amount check = .ok f) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (incrementOnceFunction ∈ fs ∧
          ∀ amount check, .inc amount check ∈ m.runtimeOperations →
            ∃ ordinal f, f ∈ fs ∧ ResidentReferenceCount.incrementFunction ordinal amount check = .ok f) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, PureCoreHelper f)
        (ResidentReferenceCount.internalizeIncrements m false) := by
      unfold ResidentReferenceCount.internalizeIncrements
      simp only [Bool.false_eq_true, ite_false]
      step_post
      have hMapM := ‹(m.runtimeOperations.filter ResidentReferenceCount.isIncrement).toList.zipIdx.toArray.mapM _ = Except.ok _›
      have hFor := ‹forIn _ _ _ = Except.ok _›
      obtain ⟨hInitIn, hAll⟩ := forIn_push_has_all
        (fun b => ResidentReferenceCount.LinkError.reservedDeclaration (Binding.name b))
        Binding.function Binding.name _ _ _ hFor
      have hOnceIn : incrementOnceFunction ∈ (‹Array Function›) := by
        apply hInitIn
        refine Array.mem_map.mpr ⟨incrementOnceFunction, Array.mem_push_self, ?_⟩
        exact congrArg (fun b => { incrementOnceFunction with body := b })
          (((HelperStays.ResidentReferenceCount_rewrites (W := fun _ => False)
            (fun _ h => h.elim) incrementOnceFunction).same incrementOnceFunction_pure.settled).body)
      refine ⟨incrementOnceFunction :: ((‹Array Binding›).map Binding.function).toList, ⟨List.mem_cons_self .., ?_⟩, ?_, ?_⟩
      · intro amount check hInc
        obtain ⟨ord, hZip⟩ := mem_zipIdx_exists ((Array.mem_filter (p := ResidentReferenceCount.isIncrement)).mpr ⟨hInc, rfl⟩)
        obtain ⟨b, hb, hOk⟩ := mapM_image hMapM (.inc amount check, ord) hZip
        have hF : ResidentReferenceCount.incrementFunction ord amount check = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentReferenceCount.incrementFunction ord amount check = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentReferenceCount.incrementFunction ord amount check = .ok _›)
        exact ⟨ord, _, List.mem_cons_of_mem _ (Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb)), hF⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hR
        · exact ⟨_, hOnceIn, .refl _⟩
        · obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hR)
          exact ⟨_, hAll b hb, .refl _⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hR
        · exact incrementOnceFunction_pure
        · obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hR)
          obtain ⟨⟨op, ord⟩, _, hOk⟩ := array_mapM_mem_local hMapM b hb
          exact post_of (P := fun b' => PureCoreHelper (Binding.function b')) hOk
            (by step_post; exact incrementFunction_pure ‹ResidentReferenceCount.incrementFunction ord _ _ = .ok _›)
    exact hP out (transform_ok (by simpa [applyStep] using ok))

end RCSpecs

section ConstructorSpecs
open private installBinding Binding Binding.function from Fir.Wasm.Emit.ResidentConstructor

/-- Step `.constructors` installs `ResidentConstructor.constructorFunction` for every `.allocCtor` op. -/
theorem constructors_spec :
    CoreStepSpec .constructors (fun m fs =>
      ∀ op ∈ m.runtimeOperations, ResidentConstructor.isConstructor op = true →
        ∃ ordinal f, f ∈ fs ∧ ResidentConstructor.constructorFunction ordinal op = .ok f) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (∀ op ∈ m.runtimeOperations, ResidentConstructor.isConstructor op = true →
          ∃ ordinal f, f ∈ fs ∧ ResidentConstructor.constructorFunction ordinal op = .ok f) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, CoreHelper f)
        (ResidentConstructor.internalizeConstructors m false) := by
      unfold ResidentConstructor.internalizeConstructors
      simp only [Bool.false_eq_true, ite_false]
      step_post
      have hMapM := ‹(m.runtimeOperations.filter ResidentConstructor.isConstructor).toList.zipIdx.toArray.mapM _ = Except.ok _›
      have hAll := foldlM_install_has_all Binding.function
        (fun a x b h => by
          revert b h; change Post (fun b => (∀ f ∈ a, f ∈ b) ∧ Binding.function x ∈ b) (installBinding a x)
          unfold installBinding; step_post
          exact ⟨fun _ hf => Array.mem_push_of_mem _ hf, Array.mem_push_self⟩)
        ‹_›
      refine ⟨((‹Array Binding›).map Binding.function).toList, ?_, ?_, ?_⟩
      · intro op hOp hC
        obtain ⟨ord, hZip⟩ := mem_zipIdx_exists (Array.mem_filter.mpr ⟨hOp, hC⟩)
        obtain ⟨b, hb, hOk⟩ := mapM_image hMapM (op, ord) hZip
        have hF : ResidentConstructor.constructorFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentConstructor.constructorFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentConstructor.constructorFunction ord op = .ok _›)
        exact ⟨ord, _, Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb), hF⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        exact ⟨_, hAll b hb, .refl _⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        obtain ⟨⟨op, ord⟩, _, hOk⟩ := array_mapM_mem_local hMapM b hb
        have hF : ResidentConstructor.constructorFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentConstructor.constructorFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentConstructor.constructorFunction ord op = .ok _›)
        exact constructorFunction_core hF
    exact hP out (transform_ok (by simpa [applyStep] using ok))

end ConstructorSpecs

section LiteralSpecs
open private installBinding internalizeMatching Binding Binding.function from Fir.Wasm.Emit.ResidentLiteral

private theorem literals_spec (pred : RuntimeOp → Bool) (step : ResidentLinker.Step)
    (hNT : isTailCallStep step = false) (hNM : requiresMaterializedBodies step = false)
    (hEqStep : ∀ m, applyStep false step m = transform (if pred (.literal (.nat 0) .tagged) then "immediate Naturals" else "String literals")
      (internalizeMatching pred · false) m) :
    CoreStepSpec step (fun m fs =>
      ∀ op ∈ m.runtimeOperations, pred op = true →
        ∃ ordinal f, f ∈ fs ∧ ResidentLiteral.literalFunction ordinal op = .ok f) where
  notTail := hNT
  notMat := hNM
  install m out ok := by
    rw [hEqStep] at ok; replace ok := transform_ok ok
    have hP : Post (fun o => ∃ fs,
        (∀ op ∈ m.runtimeOperations, pred op = true →
          ∃ ordinal f, f ∈ fs ∧ ResidentLiteral.literalFunction ordinal op = .ok f) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, CoreHelper f)
        (internalizeMatching pred m false) := by
      unfold internalizeMatching
      simp only [Bool.false_eq_true, ite_false]
      step_post
      have hMapM := ‹(m.runtimeOperations.filter pred).toList.zipIdx.toArray.mapM _ = Except.ok _›
      have hAll := foldlM_install_has_all Binding.function
        (fun a x b h => by
          revert b h; change Post (fun b => (∀ f ∈ a, f ∈ b) ∧ Binding.function x ∈ b) (installBinding a x)
          unfold installBinding; step_post
          exact ⟨fun _ hf => Array.mem_push_of_mem _ hf, Array.mem_push_self⟩)
        ‹_›
      refine ⟨((‹Array Binding›).map Binding.function).toList, ?_, ?_, ?_⟩
      · intro op hOp hP
        obtain ⟨ord, hZip⟩ := mem_zipIdx_exists (Array.mem_filter.mpr ⟨hOp, hP⟩)
        obtain ⟨b, hb, hOk⟩ := mapM_image hMapM (op, ord) hZip
        have hF : ResidentLiteral.literalFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentLiteral.literalFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentLiteral.literalFunction ord op = .ok _›)
        exact ⟨ord, _, Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb), hF⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        exact ⟨_, hAll b hb, .refl _⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        obtain ⟨⟨op, ord⟩, _, hOk⟩ := array_mapM_mem_local hMapM b hb
        have hF : ResidentLiteral.literalFunction ord op = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentLiteral.literalFunction ord op = .ok (Binding.function b')) hOk
            (by step_post; exact ‹ResidentLiteral.literalFunction ord op = .ok _›)
        exact literalFunction_core hF
    exact hP out ok

/-- Step `.immediateNaturals` installs `ResidentLiteral.literalFunction` for every natural literal. -/
theorem immediateNaturals_spec :
    CoreStepSpec .immediateNaturals (fun m fs =>
      ∀ op ∈ m.runtimeOperations, ResidentLiteral.isNaturalLiteral op = true →
        ∃ ordinal f, f ∈ fs ∧ ResidentLiteral.literalFunction ordinal op = .ok f) :=
  literals_spec ResidentLiteral.isNaturalLiteral .immediateNaturals rfl rfl (fun _ => rfl)

/-- Step `.stringLiterals` installs `ResidentLiteral.literalFunction` for every string literal. -/
theorem stringLiterals_spec :
    CoreStepSpec .stringLiterals (fun m fs =>
      ∀ op ∈ m.runtimeOperations, ResidentLiteral.isStringLiteral op = true →
        ∃ ordinal f, f ∈ fs ∧ ResidentLiteral.literalFunction ordinal op = .ok f) :=
  literals_spec ResidentLiteral.isStringLiteral .stringLiterals rfl rfl (fun _ => rfl)

end LiteralSpecs

section PartialApplySpecs
open private HelperKey HelperKey.mk HelperKey.fields HelperKey.result helperKey? collectHelperKeys
  Binding Binding.function partialApplicationFunctionForKey
  from Fir.Wasm.Emit.ResidentClosureAllocation

local instance : LawfulBEq HelperKey where
  eq_of_beq {a b} h := by
    cases a; cases b
    change ((_ == _) && (_ == _)) = true at h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
  rfl {a} := by
    cases a
    change ((_ == _) && (_ == _)) = true
    simp

local instance : LawfulHashable HelperKey where
  hash_eq {a b} h := by rw [eq_of_beq h]

private theorem collectHelperKeys_mem {ops : Array RuntimeOp} {op : RuntimeOp} {k : HelperKey}
    (hOp : op ∈ ops) (hKey : helperKey? op = some k) : k ∈ collectHelperKeys ops := by
  unfold collectHelperKeys
  dsimp only
  rw [← Array.foldl_toList]
  have hStep : ∀ (xs : List RuntimeOp) (acc : Array HelperKey × Std.HashSet HelperKey),
      (∀ y, acc.2.contains y = true → y ∈ acc.1) →
      (k ∈ acc.1 ∨ ∃ o ∈ xs, helperKey? o = some k) →
      k ∈ (xs.foldl (fun (keys, seen) operation =>
        match helperKey? operation with
        | none => (keys, seen)
        | some key => if seen.contains key then (keys, seen) else (keys.push key, seen.insert key)) acc).1 := by
    intro xs
    induction xs with
    | nil => intro acc _ h; rcases h with h1 | ⟨_, h2, _⟩; exact h1; cases h2
    | cons x xs ih =>
      intro acc hInv h
      rw [List.foldl_cons]
      have hInv' : ∀ y, (match helperKey? x with
          | none => acc
          | some key => if acc.2.contains key then acc else (acc.1.push key, acc.2.insert key)).2.contains y = true →
          y ∈ (match helperKey? x with
          | none => acc
          | some key => if acc.2.contains key then acc else (acc.1.push key, acc.2.insert key)).1 := by
        intro y hy
        cases hX : helperKey? x with
        | none => simp only [hX] at hy ⊢; exact hInv y hy
        | some kx =>
          simp only [hX] at hy ⊢
          cases hC : acc.2.contains kx with
          | true => simp only [hC, ↓reduceIte] at hy ⊢; exact hInv y hy
          | false =>
            simp only [hC, Bool.false_eq_true, ↓reduceIte] at hy ⊢
            rw [Std.HashSet.contains_insert] at hy
            rcases Bool.or_eq_true_iff.mp hy with hEq | hOld
            · rw [beq_iff_eq.mp hEq]; exact Array.mem_push_self
            · exact Array.mem_push_of_mem _ (hInv y hOld)
      apply ih _ hInv'
      rcases h with hIn | ⟨o, ho, hKO⟩
      · left
        cases hX : helperKey? x with
        | none => exact hIn
        | some kx => dsimp only; split; exact hIn; exact Array.mem_push_of_mem _ hIn
      · rcases List.mem_cons.mp ho with rfl | hRest
        · left
          rw [hKO]; dsimp only
          cases hC : acc.2.contains k with
          | true => simp; exact hInv k hC
          | false => simp
        · exact .inr ⟨o, hRest, hKO⟩
  exact hStep ops.toList _ (fun _ h => by simp at h) (.inr ⟨op, Array.mem_toList_iff.mpr hOp, hKey⟩)

/-- Step `.partialApplications` installs `ResidentClosureAllocation.partialApplicationFunction`
for every `.partialApply` shape. -/
theorem partialApplications_spec :
    CoreStepSpec .partialApplications (fun m fs =>
      ∀ fn arity fixed fields result,
        .partialApply fn arity fixed fields result ∈ m.runtimeOperations →
        ∃ ordinal f, f ∈ fs ∧
          ResidentClosureAllocation.partialApplicationFunction
            (descriptorIndexMap m.closureDescriptors) ordinal fields result = .ok f) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (∀ fn arity fixed fields result,
          .partialApply fn arity fixed fields result ∈ m.runtimeOperations →
          ∃ ordinal f, f ∈ fs ∧
            ResidentClosureAllocation.partialApplicationFunction
              (descriptorIndexMap m.closureDescriptors) ordinal fields result = .ok f) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, CoreHelper f)
        (ResidentClosureAllocation.internalizePartialApplications m false) := by
      unfold ResidentClosureAllocation.internalizePartialApplications
      simp only [Bool.false_eq_true, ite_false]
      step_post
      have hMapIdx := ‹(collectHelperKeys _).mapIdxM _ = Except.ok _›
      have ⟨hFwd, hBwd⟩ := array_mapIdxM_mem hMapIdx
      refine ⟨((‹Array Binding›).map Binding.function).toList, ?_, ?_, ?_⟩
      · intro fn arity fixed fields result hPA
        have hInKeys := collectHelperKeys_mem
          ((Array.mem_filter (p := ResidentClosureAllocation.isPartialApplication)).mpr ⟨hPA, rfl⟩)
          (k := HelperKey.mk fields result) rfl
        obtain ⟨ord, hLt, hAt⟩ := Array.mem_iff_getElem.mp hInKeys
        obtain ⟨b, hb, hOk⟩ := hFwd ord _ (by rw [Array.getElem?_eq_getElem hLt, hAt])
        have hF : ResidentClosureAllocation.partialApplicationFunction
            (descriptorIndexMap m.closureDescriptors) ord fields result = .ok (Binding.function b) :=
          post_of (P := fun b' => ResidentClosureAllocation.partialApplicationFunction
            (descriptorIndexMap m.closureDescriptors) ord fields result = .ok (Binding.function b')) hOk
            (by step_post; exact ‹_›)
        exact ⟨ord, _, Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb), hF⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        exact ⟨_, Array.mem_append_right _ (Array.mem_map_of_mem hb), .refl _⟩
      · intro f hf
        obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
        obtain ⟨ord, k, _, hOk⟩ := hBwd b hb
        exact post_of (P := fun b' => CoreHelper (Binding.function b')) hOk
          (by step_post; exact partialApplicationFunction_core ‹_›)
    exact hP out (transform_ok (by simpa [applyStep] using ok))

end PartialApplySpecs

section ScalarBoxSpecs
open private installBinding runtimeName? runtimeFunction Binding Binding.function
  from Fir.Wasm.Emit.ResidentScalarBox

/-- Step `.scalarBoxesAvailable` installs the exact `ResidentScalarBox` helper for every present
small-scalar `.box`/`.unbox` op. -/
theorem scalarBoxes_spec :
    CoreStepSpec .scalarBoxesAvailable (fun m fs =>
      ∀ op f, op ∈ m.runtimeOperations → scalarBoxFunction? op = some f → f ∈ fs) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (∀ op f, op ∈ m.runtimeOperations → scalarBoxFunction? op = some f → f ∈ fs) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, CoreHelper f)
        (ResidentScalarBox.internalizeAvailable m false) := by
      unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
      simp only [Bool.false_eq_true, ite_false]
      step_post
      all_goals
        have hMapM := ‹(m.runtimeOperations.filter fun x => (runtimeName? x).isSome).mapM _ = Except.ok _›
        have hAll := foldlM_install_has_all Binding.function
          (fun a x b h => by
            revert b h; change Post (fun b => (∀ f ∈ a, f ∈ b) ∧ Binding.function x ∈ b) (installBinding a x)
            unfold installBinding; step_post
            all_goals
              first
              | exact ⟨fun _ hf => Array.mem_push_of_mem _ hf, Array.mem_push_self⟩
              | (have hEq : _ = Binding.function x := beq_iff_eq.mp ‹_›
                 exact ⟨fun _ hf => hf, hEq ▸ Array.mem_of_find?_eq_some ‹_›⟩))
          ‹_›
        refine ⟨((‹Array Binding›).map Binding.function).toList, ?_, ?_, ?_⟩
        · intro op f hOp hSB
          have hNameSome : (runtimeName? op).isSome = true := by
            cases op with
            | box s r => cases s <;> cases r <;> simp [scalarBoxFunction?] at hSB <;> rfl
            | unbox s => cases s <;> simp [scalarBoxFunction?] at hSB <;> rfl
            | _ => simp [scalarBoxFunction?] at hSB
          obtain ⟨b, hb, hOk⟩ := mapM_image hMapM op (Array.mem_filter.mpr ⟨hOp, hNameSome⟩)
          have hRF : runtimeFunction op = .ok (Binding.function b) :=
            post_of (P := fun b' => runtimeFunction op = .ok (Binding.function b')) hOk
              (by step_post; exact ‹runtimeFunction op = .ok _›)
          have hEqF : Binding.function b = f := by
            cases op with
            | box s r =>
              cases s <;> cases r <;> simp [scalarBoxFunction?] at hSB <;>
                subst hSB <;> exact (Except.ok.inj hRF).symm
            | unbox s =>
              cases s <;> simp [scalarBoxFunction?] at hSB <;>
                subst hSB <;> exact (Except.ok.inj hRF).symm
            | _ => simp [scalarBoxFunction?] at hSB
          rw [← hEqF]
          exact Array.mem_toList_iff.mpr (Array.mem_map_of_mem hb)
        · intro f hf
          obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
          have hIn := hAll b hb
          refine ⟨_, ?_, .refl _⟩
          first | exact hIn | exact Array.mem_push_of_mem _ hIn
        · intro f hf
          obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hf)
          obtain ⟨op, _, hOk⟩ := array_mapM_mem_local hMapM b hb
          have hRF : runtimeFunction op = .ok (Binding.function b) :=
            post_of (P := fun b' => runtimeFunction op = .ok (Binding.function b')) hOk
              (by step_post; exact ‹runtimeFunction op = .ok _›)
          exact scalarBox_runtimeFunction_core hRF
    exact hP out (transform_ok (by simpa [applyStep] using ok))

end ScalarBoxSpecs

section FloatSpecs
open private internalizeRuntime internalizeRuntimeOne runtimeName? runtimeFunction
  rewriteRuntimeInstruction rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat

/-- Step `.floatAvailable` installs the exact `ResidentFloat` helper for every present
float `.box`/`.unbox` op. -/
theorem floatBoxUnbox_spec :
    CoreStepSpec .floatAvailable (fun m fs =>
      ∀ op f, op ∈ m.runtimeOperations → floatBoxUnboxFunction? op = some f → f ∈ fs) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    have hP : Post (fun o => ∃ fs,
        (∀ op f, op ∈ m.runtimeOperations → floatBoxUnboxFunction? op = some f → f ∈ fs) ∧
        Has o.functions fs ∧ ∀ f ∈ fs, CoreHelper f)
        (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      step_post
      all_goals
        first
        | (have hNoRun : (m.runtimeOperations.any fun o => (runtimeName? o).isSome) = false := by
             have hB := (Bool.and_eq_true _ _ |>.mp
               ‹(_ && !m.runtimeOperations.any fun operation => (runtimeName? operation).isSome) = true›).2
             simp only [Bool.not_eq_true'] at hB
             exact hB
           refine ⟨[], ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
           intro op f hOp hFB
           have hAt : (runtimeName? op).isSome = false := by
             cases hS : (runtimeName? op).isSome
             · rfl
             · exact absurd (Array.any_eq_true'.mpr ⟨op, hOp, hS⟩) (by rw [hNoRun]; decide)
           cases op with
           | box s r => cases s <;> cases r <;> simp [floatBoxUnboxFunction?] at hFB <;> simp [runtimeName?] at hAt
           | unbox s => cases s <;> simp [floatBoxUnboxFunction?] at hFB <;> simp [runtimeName?] at hAt
           | _ => simp [floatBoxUnboxFunction?] at hFB)
        | (have hRun := ‹internalizeRuntime m = Except.ok _›
           unfold internalizeRuntime at hRun
           rw [← Array.foldlM_toList] at hRun
           have hFold : ∀ (xs : List RuntimeOp) (a b : Fir.Wasm.Module),
               xs.foldlM internalizeRuntimeOne a = .ok b →
               ∃ fs : List Function,
                 (∀ op ∈ xs, ∀ f, floatBoxUnboxFunction? op = some f → f ∈ fs) ∧
                 Has b.functions fs ∧ ∀ f ∈ fs, CoreHelper f := by
             intro xs
             induction xs with
             | nil => intro _ _ h; cases h; exact ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
             | cons x xs ih =>
               intro a b h
               rw [List.foldlM_cons] at h
               obtain ⟨mid, h1, h2⟩ := bind_ok h
               obtain ⟨fs, hIn, hHas, hCore⟩ := ih mid b h2
               have hOne : Post (fun c => ∃ f1, runtimeFunction x = .ok f1 ∧ f1 ∈ c.functions)
                   (internalizeRuntimeOne a x) := by
                 unfold internalizeRuntimeOne
                 step_post; exact ⟨_, ‹_›, Array.mem_push_self⟩
               obtain ⟨f1, hF1Ok, hF1In⟩ := hOne mid h1
               have hF1Core := float_runtimeFunction_core hF1Ok
               have hStay : Stay mid.functions b.functions := by
                 have hStepStay : ∀ (ys : List RuntimeOp) (c d : Fir.Wasm.Module),
                     ys.foldlM internalizeRuntimeOne c = .ok d → Stay c.functions d.functions := by
                   intro ys
                   induction ys with
                   | nil => intro c d hY; cases hY; exact .refl _
                   | cons y ys ihy =>
                     intro c d hY
                     rw [List.foldlM_cons] at hY
                     obtain ⟨e, he1, he2⟩ := bind_ok hY
                     have h1 : Post (fun e' => Stay c.functions e'.functions) (internalizeRuntimeOne c y) := by
                       unfold internalizeRuntimeOne
                       step_post
                       exact (Stay.map fun g s =>
                         (HelperStays.float_rewrites (W := fun _ => False) (fun h => h.elim) _ g).same s).push _
                     exact (h1 e he1).trans (ihy e d he2)
                 exact hStepStay xs mid b h2
               obtain ⟨g1, hg1, hSame1⟩ := hStay f1 hF1In hF1Core.settled
               refine ⟨f1 :: fs, fun op hop f hFB => ?_, fun f hf => ?_, fun f hf => ?_⟩
               · rcases List.mem_cons.mp hop with rfl | hR
                 · rw [List.mem_cons]; left
                   cases op with
                   | box s r =>
                     cases s <;> cases r <;> simp [floatBoxUnboxFunction?] at hFB <;>
                       subst hFB <;> exact Except.ok.inj hF1Ok
                   | unbox s =>
                     cases s <;> simp [floatBoxUnboxFunction?] at hFB <;>
                       subst hFB <;> exact Except.ok.inj hF1Ok
                   | _ => simp [floatBoxUnboxFunction?] at hFB
                 · exact List.mem_cons_of_mem _ (hIn op hR f hFB)
               · rcases List.mem_cons.mp hf with rfl | hR
                 · exact ⟨g1, hg1, hSame1⟩
                 · exact hHas f hR
               · rcases List.mem_cons.mp hf with rfl | hR
                 · exact hF1Core
                 · exact hCore f hR
           obtain ⟨fs, hIn, hHasMid, hCore⟩ := hFold _ m _ hRun
           refine ⟨fs, fun op f hOp hFB => ?_, fun g hg => ?_, hCore⟩
           · have hNameSome : (runtimeName? op).isSome = true := by
               cases op with
               | box s r => cases s <;> cases r <;> simp [floatBoxUnboxFunction?] at hFB <;> rfl
               | unbox s => cases s <;> simp [floatBoxUnboxFunction?] at hFB <;> rfl
               | _ => simp [floatBoxUnboxFunction?] at hFB
             exact hIn op (Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨hOp, hNameSome⟩)) f hFB
           · obtain ⟨k, hk, hSame⟩ := hHasMid g hg
             exact ⟨_, Array.mem_append_left _ (Array.mem_map_of_mem hk),
               hSame.trans ((HelperStays.floatExternal_rewrites (W := fun _ => False)
                 (HelperStays.absent_filter HelperStays.Float_none _) k).same
                 (hSame.settled (hCore g hg).settled))⟩)
    exact hP out (transform_ok (by simpa [applyStep] using ok))

end FloatSpecs

/-! ## 6. Policy splits and end-to-end `compiled_*_ships` theorems -/

private theorem availableCommonSteps_filter_split (m : Fir.Wasm.Module) :
    (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).toList =
      ([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => m.runtimeOperations.contains .getTag
          | .isShared => m.runtimeOperations.contains .isShared
          | _ => true) ++
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable] ++
      [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
        .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
        .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
        .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals,
        .fallbacksAvailable, .directSelfTailCallsAvailable] := by
  simp only [ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
    ResidentLinker.closedApplicationFamilySteps, Array.toList_append, Array.toList_filter,
    List.filter_cons, List.filter_nil, List.append_assoc]
  cases m.runtimeOperations.contains .getTag <;> cases m.runtimeOperations.contains .isShared <;> rfl

/-- `.getTag` helper stays unchanged in `art.linked.functions` whenever `.getTag` is in `art.source`. -/
theorem compiled_getTag_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : .getTag ∈ art.source.runtimeOperations) :
    Kept art.linked.functions [ResidentRuntime.getTagFunction] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : .getTag ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => rfl) has
  have hIn : .getTag ∈ (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only
    rw [availableCommonSteps_filter_split]
    simp [hOpPrep]
  obtain ⟨_, _, _, rfl, hKept⟩ := link_pure_ships getTag_spec rfl hIn hLink
  exact hKept

/-- `.isShared` helper stays unchanged in `art.linked.functions` whenever `.isShared` is in `art.source`. -/
theorem compiled_isShared_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : .isShared ∈ art.source.runtimeOperations) :
    Kept art.linked.functions [ResidentRuntime.isSharedFunction] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : .isShared ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => rfl) has
  have hIn : .isShared ∈ (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only
    rw [availableCommonSteps_filter_split]
    simp [hOpPrep]
  obtain ⟨_, _, _, rfl, hKept⟩ := link_pure_ships isShared_spec rfl hIn hLink
  exact hKept

open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount in
/-- `ResidentReferenceCount.incrementOnceFunction` stays unchanged in `art.linked.functions`. -/
theorem compiled_incrementOnce_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions [incrementOnceFunction] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hIn : .increments ∈ (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only
    rw [availableCommonSteps_filter_split]; simp
  obtain ⟨_, fs, _, ⟨hOnce, _⟩, hKept⟩ := link_pure_ships increments_spec rfl hIn hLink
  exact Kept.sub_list hKept fun f hf => by rw [List.mem_singleton.mp hf]; exact hOnce

open private readProjectionFunction from Fir.Wasm.Emit.ResidentRuntime in
/-- Every supported `.objectProj` or `.scalarProj` in `art.source.runtimeOperations` ships its
exact `ResidentRuntime` read-projection helper unchanged in `art.linked.functions`. -/
theorem compiled_readProjection_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (supp : ResidentRuntime.supportsReadProjection op = true) :
    ∃ f, readProjectionFunction op = .ok f ∧ Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?] at supp <;> rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at supp; simp [ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?] at supp
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable]) ++ .readProjections :: post) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ ([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    cases op <;> simp [ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?] at supp
    all_goals
      rcases List.mem_append.mp hs with h1 | h2
      · have hMem := (List.mem_filter.mp h1).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · rw [List.mem_singleton.mp h2]; exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_pure_ships_op readProjections_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at supp; simp [ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?] at supp) hOpPrep hSplit' hPres hLink
  obtain ⟨f, hfIn, hOk⟩ := hP op hOpT supp
  exact ⟨f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

/-- Every `.objectSet` / `.scalarSet` in `art.source.runtimeOperations` ships its exact
`ResidentMutation.setterFunction` helper unchanged in `art.linked.functions`. -/
theorem compiled_setter_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (hSet : ResidentMutation.isSetter op = true) :
    ∃ ordinal f, ResidentMutation.setterFunction ordinal op = .ok f ∧ Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [ResidentMutation.isSetter] at hSet <;> rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at hSet; simp [ResidentMutation.isSetter] at hSet
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications]) ++
        .setters :: post) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ ([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    cases op <;> simp [ResidentMutation.isSetter] at hSet
    all_goals
      rcases List.mem_append.mp hs with h1 | h2
      · have hMem := (List.mem_filter.mp h1).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_pure_ships_op setters_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at hSet; simp [ResidentMutation.isSetter] at hSet) hOpPrep hSplit' hPres hLink
  obtain ⟨ord, f, hfIn, hOk⟩ := hP op hOpT hSet
  exact ⟨ord, f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

/-- Every `.setTag` in `art.source.runtimeOperations` ships its exact
`ResidentMutation.tagSetterFunction` helper unchanged in `art.linked.functions`. -/
theorem compiled_tagSetter_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (hTag : ResidentMutation.isTagSetter op = true) :
    ∃ ordinal f, ResidentMutation.tagSetterFunction ordinal op = .ok f ∧ Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [ResidentMutation.isTagSetter] at hTag; rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at hTag; simp [ResidentMutation.isTagSetter] at hTag
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases]) ++ .tagSetters :: post) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ ([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    cases op <;> simp [ResidentMutation.isTagSetter] at hTag
    rcases List.mem_append.mp hs with h1 | h2
    · have hMem := (List.mem_filter.mp h1).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_pure_ships_op tagSetters_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at hTag; simp [ResidentMutation.isTagSetter] at hTag) hOpPrep hSplit' hPres hLink
  obtain ⟨ord, f, hfIn, hOk⟩ := hP op hOpT hTag
  exact ⟨ord, f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

/-- Every `.inc amount check` in `art.source.runtimeOperations` ships its exact
`ResidentReferenceCount.incrementFunction` helper unchanged in `art.linked.functions`. -/
theorem compiled_increment_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {amount : Nat} {check : Bool}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : .inc amount check ∈ art.source.runtimeOperations) :
    ∃ ordinal f, ResidentReferenceCount.incrementFunction ordinal amount check = .ok f ∧
      Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : .inc amount check ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => rfl) has
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters]) ++ .increments :: post) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ ([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters],
      isTailCallStep s = false ∧ touches s (.inc amount check) = false := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · have hMem := (List.mem_filter.mp h1).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, ⟨_, hP⟩, hKept⟩ := link_pure_ships_op increments_spec rfl
    (prepare_noRewind art.source) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) hOpPrep hSplit' hPres hLink
  obtain ⟨ord, f, hfIn, hOk⟩ := hP amount check hOpT
  exact ⟨ord, f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

/-- Every `.allocCtor` in `art.source.runtimeOperations` ships its exact
`ResidentConstructor.constructorFunction` helper unchanged in `art.linked.functions`. -/
theorem compiled_constructor_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (hCtor : ResidentConstructor.isConstructor op = true) :
    ∃ ordinal f, ResidentConstructor.constructorFunction ordinal op = .ok f ∧
      Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [ResidentConstructor.isConstructor] at hCtor; rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at hCtor; simp [ResidentConstructor.isConstructor] at hCtor
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        .allocator :: ([.closureProjections, .closureMatches] ++ .constructors :: post)) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ (([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++ [.closureProjections, .closureMatches],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    cases op <;> simp [ResidentConstructor.isConstructor] at hCtor
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · have hMem := (List.mem_filter.mp h1a).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b
        rcases h1b with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_core_ships_op constructors_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at hCtor; simp [ResidentConstructor.isConstructor] at hCtor) hOpPrep hSplit' hPres hLink
  obtain ⟨ord, f, hfIn, hOk⟩ := hP op hOpT hCtor
  exact ⟨ord, f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

/-- Every natural literal in `art.source.runtimeOperations` ships its exact
`ResidentLiteral.literalFunction` helper unchanged in `art.linked.functions`. -/
theorem compiled_naturalLiteral_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (hNat : ResidentLiteral.isNaturalLiteral op = true) :
    ∃ ordinal f, ResidentLiteral.literalFunction ordinal op = .ok f ∧
      Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [ResidentLiteral.isNaturalLiteral,
      ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hNat; rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at hNat; simp [ResidentLiteral.isNaturalLiteral,
      ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hNat
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        .allocator :: ([.closureProjections, .closureMatches, .constructors] ++ .immediateNaturals :: post)) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ (([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        [.closureProjections, .closureMatches, .constructors],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    cases op <;> simp [ResidentLiteral.isNaturalLiteral,
      ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hNat
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · have hMem := (List.mem_filter.mp h1a).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b
        rcases h1b with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_core_ships_op immediateNaturals_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at hNat; simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, ResidentLiteral.isBigNatural] at hNat) hOpPrep hSplit' hPres hLink
  obtain ⟨ord, f, hfIn, hOk⟩ := hP op hOpT hNat
  exact ⟨ord, f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

/-- The step for the partial applications meets every `.partialApply` of the source, with the binary name of its
function, in a module with the closure tables of the prepared source. -/
theorem compiled_at_partialApplications {P : Fir.Wasm.Module → List Function → Prop}
    (spec : CoreStepSpec .partialApplications P)
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    {fn : Name} {arity fixed : Nat} {fields : Array AbiKind} {result : AbiKind}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : .partialApply fn arity fixed fields result ∈ art.source.runtimeOperations) :
    ∃ m fs, ClosureTables.tables m = ClosureTables.tables (BinaryNames.prepare art.source) ∧
      .partialApply (BinaryNames.reference art.source fn) arity fixed fields result ∈ m.runtimeOperations ∧
      P m fs ∧ Kept art.linked.functions fs := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep := prepare_partialApply_mem has
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        .allocator :: ([.closureProjections, .closureMatches, .constructors, .immediateNaturals] ++
          .partialApplications :: post)) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ (([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        [.closureProjections, .closureMatches, .constructors, .immediateNaturals],
      isTailCallStep s = false ∧
        touches s (.partialApply (BinaryNames.reference art.source fn) arity fixed fields result) = false := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · have hMem := (List.mem_filter.mp h1a).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b
        rcases h1b with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  exact link_core_ships_op spec rfl (prepare_noRewind art.source) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) hOpPrep hSplit' hPres
    hLink

/-- Every `.partialApply` in `art.source.runtimeOperations` ships its exact
`ResidentClosureAllocation.partialApplicationFunction` helper (using `art.source.closureDescriptors`)
unchanged in `art.linked.functions`. -/
theorem compiled_partialApply_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    {fn : Name} {arity fixed : Nat} {fields : Array AbiKind} {result : AbiKind}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : .partialApply fn arity fixed fields result ∈ art.source.runtimeOperations) :
    ∃ ordinal f,
      ResidentClosureAllocation.partialApplicationFunction
        (descriptorIndexMap art.source.closureDescriptors) ordinal fields result = .ok f ∧
      Kept art.linked.functions [f] := by
  obtain ⟨m_t, fs, hTab, hOpT, hP, hKept⟩ := compiled_at_partialApplications partialApplications_spec ok has
  have hDescEq : m_t.closureDescriptors = art.source.closureDescriptors :=
    (congrArg Prod.snd hTab).trans (ClosureTables.prepared art.source).2
  obtain ⟨ord, f, hfIn, hOk⟩ := hP _ arity fixed fields result hOpT
  rw [hDescEq] at hOk
  exact ⟨ord, f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

/-- Every supported small-scalar `.box`/`.unbox` in `art.source.runtimeOperations` ships its exact
`ResidentScalarBox` helper unchanged in `art.linked.functions`. -/
theorem compiled_scalarBox_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp} {f : Function}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (hSB : scalarBoxFunction? op = some f) :
    Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [scalarBoxFunction?] at hSB <;> rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at hSB; simp [scalarBoxFunction?] at hSB
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        .allocator :: ([.closureProjections, .closureMatches, .constructors, .immediateNaturals,
          .partialApplications, .setters, .increments, .releases, .tagSetters, .cacheSets] ++
          .scalarBoxesAvailable :: post)) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ (([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        [.closureProjections, .closureMatches, .constructors, .immediateNaturals,
          .partialApplications, .setters, .increments, .releases, .tagSetters, .cacheSets],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    cases op <;> simp [scalarBoxFunction?] at hSB
    all_goals
      rcases List.mem_append.mp hs with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · have hMem := (List.mem_filter.mp h1a).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b
          rcases h1b with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_core_ships_op scalarBoxes_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at hSB; simp [scalarBoxFunction?] at hSB) hOpPrep hSplit' hPres hLink
  have hfIn := hP op f hOpT hSB
  exact Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn

/-- Every supported float `.box`/`.unbox` in `art.source.runtimeOperations` ships its exact
`ResidentFloat` helper unchanged in `art.linked.functions`. -/
theorem compiled_floatBoxUnbox_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp} {f : Function}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (hFB : floatBoxUnboxFunction? op = some f) :
    Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [floatBoxUnboxFunction?] at hFB <;> rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at hFB; simp [floatBoxUnboxFunction?] at hFB
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        .allocator :: ([.closureProjections, .closureMatches, .constructors, .immediateNaturals,
          .partialApplications, .setters, .increments, .releases, .tagSetters, .cacheSets,
          .scalarBoxesAvailable, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
          .fixedWidthAvailable] ++ .floatAvailable :: post)) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ (([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        [.closureProjections, .closureMatches, .constructors, .immediateNaturals,
          .partialApplications, .setters, .increments, .releases, .tagSetters, .cacheSets,
          .scalarBoxesAvailable, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
          .fixedWidthAvailable],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    have hNotBox : touches .scalarBoxesAvailable op = false := by
      cases op with
      | box sc r => cases sc <;> cases r <;> simp [floatBoxUnboxFunction?] at hFB <;> rfl
      | unbox sc => cases sc <;> simp [floatBoxUnboxFunction?] at hFB <;> rfl
      | _ => simp [floatBoxUnboxFunction?] at hFB
    cases op <;> simp [floatBoxUnboxFunction?] at hFB
    all_goals
      rcases List.mem_append.mp hs with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · have hMem := (List.mem_filter.mp h1a).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b
          rcases h1b with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, hNotBox⟩ | exact ⟨rfl, rfl⟩
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_core_ships_op floatBoxUnbox_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at hFB; simp [floatBoxUnboxFunction?] at hFB) hOpPrep hSplit' hPres hLink
  have hfIn := hP op f hOpT hFB
  exact Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn

/-- Every UTF-8 string literal in `art.source.runtimeOperations` ships its exact
`ResidentLiteral.literalFunction` helper unchanged in `art.linked.functions`. -/
theorem compiled_stringLiteral_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (has : op ∈ art.source.runtimeOperations)
    (hStr : ResidentLiteral.isStringLiteral op = true) :
    ∃ ordinal f, ResidentLiteral.literalFunction ordinal op = .ok f ∧
      Kept art.linked.functions [f] := by
  obtain ⟨d, hLink⟩ := compileBinaryArtifact_decomp ok
  have hOpPrep : op ∈ (BinaryNames.prepare art.source).runtimeOperations :=
    prepare_op_mem (fun _ => by cases op <;> simp [ResidentLiteral.isStringLiteral] at hStr; rfl) has
  have hNotDec : ∀ a c o, op ≠ .dec a c o := by
    intro a c o hEq; rw [hEq] at hStr; simp [ResidentLiteral.isStringLiteral] at hStr
  have hSplit := availableCommonSteps_filter_split (BinaryNames.prepare art.source)
  obtain ⟨post, hSplit'⟩ : ∃ post, (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((([.getTag, .isShared].filter fun s =>
          match s with
          | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
          | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
          | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        .allocator :: ([.closureProjections, .closureMatches, .constructors, .immediateNaturals,
          .partialApplications, .setters, .increments, .releases, .tagSetters, .cacheSets,
          .scalarBoxesAvailable, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
          .fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable,
          .byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable, .platformAvailable,
          .usizeAvailable, .stringOperationsAvailable, .hashAvailable, .nameAvailable] ++
          .stringLiterals :: post)) :=
    ⟨_, by unfold ResidentLinker.closedApplicationAvailablePolicy; dsimp only; rw [hSplit]; simp [List.append_assoc]; rfl⟩
  have hPres : ∀ s ∈ (([.getTag, .isShared].filter fun s =>
        match s with
        | .getTag => (BinaryNames.prepare art.source).runtimeOperations.contains .getTag
        | .isShared => (BinaryNames.prepare art.source).runtimeOperations.contains .isShared
        | _ => true) ++ [.getObjTagNatAvailable, .readProjections]) ++
        [.closureProjections, .closureMatches, .constructors, .immediateNaturals,
          .partialApplications, .setters, .increments, .releases, .tagSetters, .cacheSets,
          .scalarBoxesAvailable, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
          .fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable,
          .byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable, .platformAvailable,
          .usizeAvailable, .stringOperationsAvailable, .hashAvailable, .nameAvailable],
      isTailCallStep s = false ∧ touches s op = false := by
    intro s hs
    cases op with
    | literal lit res =>
      cases lit <;> simp [ResidentLiteral.isStringLiteral] at hStr
      rcases List.mem_append.mp hs with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · have hMem := (List.mem_filter.mp h1a).1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl <;> exact ⟨rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b
          rcases h1b with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl⟩
    | _ => simp [ResidentLiteral.isStringLiteral] at hStr
  obtain ⟨m_t, fs, _, hOpT, hP, hKept⟩ := link_core_ships_op stringLiterals_spec rfl
    (prepare_noRewind art.source) hNotDec (fun _ _ h => by rw [h] at hStr; simp [ResidentLiteral.isStringLiteral] at hStr) hOpPrep hSplit' hPres hLink
  obtain ⟨ord, f, hfIn, hOk⟩ := hP op hOpT hStr
  exact ⟨ord, f, hOk, Kept.sub_list hKept fun g hg => by rw [List.mem_singleton.mp hg]; exact hfIn⟩

open private readProjectionFunction from Fir.Wasm.Emit.ResidentRuntime in
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount in
/-- **Umbrella theorem (`compiled_core_ships`):**
For every binary artifact produced by `compileBinaryArtifact program entries = .ok art`,
All 17 proved core resident helper families (allocator + release helpers + reads + writes +
increments + constructors + partial applications + small-scalar/float boxes & unboxes +
natural & string literals) ship their exact generated helpers unchanged (up to `HelperStays.Same`)
in `art.linked.functions`. -/
theorem compiled_core_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    (∃ k, HeapStart art.linked k ∧ Settled (ResidentAllocator.allocateFunction k)) ∧
    Shipped art.source.closureDescriptors art.linked.functions ∧
    Kept art.linked.functions [incrementOnceFunction] ∧
    (.getTag ∈ art.source.runtimeOperations → Kept art.linked.functions [ResidentRuntime.getTagFunction]) ∧
    (.isShared ∈ art.source.runtimeOperations → Kept art.linked.functions [ResidentRuntime.isSharedFunction]) ∧
    (∀ op ∈ art.source.runtimeOperations, ResidentRuntime.supportsReadProjection op = true →
      ∃ f, readProjectionFunction op = .ok f ∧ Kept art.linked.functions [f]) ∧
    (∀ op ∈ art.source.runtimeOperations, ResidentMutation.isSetter op = true →
      ∃ ordinal f, ResidentMutation.setterFunction ordinal op = .ok f ∧ Kept art.linked.functions [f]) ∧
    (∀ op ∈ art.source.runtimeOperations, ResidentMutation.isTagSetter op = true →
      ∃ ordinal f, ResidentMutation.tagSetterFunction ordinal op = .ok f ∧ Kept art.linked.functions [f]) ∧
    (∀ amount check, .inc amount check ∈ art.source.runtimeOperations →
      ∃ ordinal f, ResidentReferenceCount.incrementFunction ordinal amount check = .ok f ∧ Kept art.linked.functions [f]) ∧
    (∀ op ∈ art.source.runtimeOperations, ResidentConstructor.isConstructor op = true →
      ∃ ordinal f, ResidentConstructor.constructorFunction ordinal op = .ok f ∧ Kept art.linked.functions [f]) ∧
    (∀ fn arity fixed fields result, .partialApply fn arity fixed fields result ∈ art.source.runtimeOperations →
      ∃ ordinal f, ResidentClosureAllocation.partialApplicationFunction
        (descriptorIndexMap art.source.closureDescriptors) ordinal fields result = .ok f ∧
        Kept art.linked.functions [f]) ∧
    (∀ op ∈ art.source.runtimeOperations, ResidentLiteral.isNaturalLiteral op = true →
      ∃ ordinal f, ResidentLiteral.literalFunction ordinal op = .ok f ∧ Kept art.linked.functions [f]) ∧
    (∀ op f, op ∈ art.source.runtimeOperations → scalarBoxFunction? op = some f →
      Kept art.linked.functions [f]) ∧
    (∀ op f, op ∈ art.source.runtimeOperations → floatBoxUnboxFunction? op = some f →
      Kept art.linked.functions [f]) ∧
    (∀ op ∈ art.source.runtimeOperations, ResidentLiteral.isStringLiteral op = true →
      ∃ ordinal f, ResidentLiteral.literalFunction ordinal op = .ok f ∧ Kept art.linked.functions [f]) :=
  ⟨compiled_allocator_ships ok,
   compiled_ships ok,
   compiled_incrementOnce_ships ok,
   compiled_getTag_ships ok,
   compiled_isShared_ships ok,
   fun _ hOp hS => compiled_readProjection_ships ok hOp hS,
   fun _ hOp hS => compiled_setter_ships ok hOp hS,
   fun _ hOp hS => compiled_tagSetter_ships ok hOp hS,
   fun _ _ hOp => compiled_increment_ships ok hOp,
   fun _ hOp hC => compiled_constructor_ships ok hOp hC,
   fun _ _ _ _ _ hPA => compiled_partialApply_ships ok hPA,
   fun _ hOp hN => compiled_naturalLiteral_ships ok hOp hN,
   fun _ _ hOp hSB => compiled_scalarBox_ships ok hOp hSB,
   fun _ _ hOp hFB => compiled_floatBoxUnbox_ships ok hOp hFB,
   fun _ hOp hS => compiled_stringLiteral_ships ok hOp hS⟩

end PipelineInfra

end FirTalos.Binary.CoreHelperStays
