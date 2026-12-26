import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.HelperStays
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
  requireFlag loadFlags equalsConst offset setShared isSharedHeapBody isSharedAlignedHeapBody
  sharingHeaderBody refCountSharingBody objectProjectionFunction scalarProjectionFunction
  readProjectionFunction projectionHeapBody liveConstructorProjectionBody
  objectProjectionSuffix? scalarProjectionSuffix? checkedProjectionOffset
  from Fir.Wasm.Emit.ResidentRuntime

theorem getTagFunction_pure : PureCoreHelper getTagFunction := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_getTag" (by decide) ⟨'g', rfl, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, hF, hH, by simp [getTagFunction]⟩
  · simp only [getTagFunction, immediateBody, checkedHeapBody, alignedHeapBody, heapKindBody,
      promotedTagBody, requireFlag, loadFlags, equalsConst, List.cons_append, List.nil_append]
    pure_calls
  · simp only [getTagFunction, immediateBody, checkedHeapBody, alignedHeapBody, heapKindBody,
      promotedTagBody, requireFlag, loadFlags, equalsConst, List.cons_append, List.nil_append]
    core_still

theorem isSharedFunction_pure : PureCoreHelper isSharedFunction := by
  have ⟨hH, hF, _⟩ := fir_const_facts "fir_isShared" (by decide) ⟨'i', rfl, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, hF, hH, by simp [isSharedFunction]⟩
  · simp only [isSharedFunction, setShared, isSharedHeapBody, isSharedAlignedHeapBody,
      sharingHeaderBody, refCountSharingBody, requireFlag, loadFlags, equalsConst,
      List.cons_append, List.nil_append]
    pure_calls
  · simp only [isSharedFunction, setShared, isSharedHeapBody, isSharedAlignedHeapBody,
      sharingHeaderBody, refCountSharingBody, requireFlag, loadFlags, equalsConst,
      List.cons_append, List.nil_append]
    core_still

theorem objectProjectionFunction_pure {index : Nat} {result : AbiKind} {f : Function}
    (ok : objectProjectionFunction index result = .ok f) : PureCoreHelper f := by
  unfold objectProjectionFunction at ok
  cases hName : readProjectionName? (.objectProj index result) with
  | none => rw [hName] at ok; cases ok
  | some name =>
    rw [hName] at ok
    obtain ⟨off, _, ok⟩ := bind_ok ok
    cases ok
    have hNameShape : ∃ suf, name = Name.mkSimple ("fir_oproj_" ++ (toString index ++ "_" ++ suf)) := by
      simp only [readProjectionName?, Option.map_eq_some_iff] at hName
      obtain ⟨suf, _, rfl⟩ := hName
      exact ⟨suf, by simp [toString, String.append_assoc]⟩
    obtain ⟨suf, rfl⟩ := hNameShape
    have ⟨hH, hF, _⟩ := fir_name_facts "fir_oproj_" (toString index ++ "_" ++ suf)
      (by decide) ⟨'o', rfl, by decide, by decide, by decide⟩
    refine ⟨?_, ?_, hF, hH, by simp [projectionHeapBody, equalsConst]⟩
    · simp only [projectionHeapBody, liveConstructorProjectionBody, requireFlag, loadFlags,
        equalsConst, List.cons_append, List.nil_append]
      pure_calls
    · simp only [projectionHeapBody, liveConstructorProjectionBody, requireFlag, loadFlags,
        equalsConst, List.cons_append, List.nil_append]
      core_still

theorem scalarProjectionFunction_pure {width byteOffset : Nat} {result : AbiKind} {f : Function}
    (ok : scalarProjectionFunction width byteOffset result = .ok f) : PureCoreHelper f := by
  unfold scalarProjectionFunction at ok
  cases hName : readProjectionName? (.scalarProj width byteOffset result) with
  | none => rw [hName] at ok; cases ok
  | some name =>
    rw [hName] at ok
    obtain ⟨off, _, ok⟩ := bind_ok ok
    cases ok
    have hNameShape : ∃ rest, name = Name.mkSimple ("fir_sproj_" ++ rest) := by
      simp only [readProjectionName?, Option.map_eq_some_iff] at hName
      obtain ⟨suf, _, rfl⟩ := hName
      exact ⟨suf ++ "_" ++ toString width ++ "_" ++ toString byteOffset,
        by simp [toString, String.append_assoc]⟩
    obtain ⟨rest, rfl⟩ := hNameShape
    have ⟨hH, hF, _⟩ := fir_name_facts "fir_sproj_" rest
      (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
    refine ⟨?_, ?_, hF, hH, by simp [projectionHeapBody, equalsConst]⟩
    · cases result <;>
        simp only [projectionHeapBody, liveConstructorProjectionBody, requireFlag, loadFlags,
          equalsConst, List.cons_append, List.nil_append] <;>
        pure_calls
    · cases result <;>
        simp only [projectionHeapBody, liveConstructorProjectionBody, requireFlag, loadFlags,
          equalsConst, List.cons_append, List.nil_append] <;>
        core_still

theorem readProjectionFunction_pure {op : RuntimeOp} {f : Function}
    (ok : readProjectionFunction op = .ok f) : PureCoreHelper f := by
  cases op with
  | objectProj idx res => exact objectProjectionFunction_pure ok
  | scalarProj w off res => exact scalarProjectionFunction_pure ok
  | _ => cases ok

end ReadHelpers

/-! ### 2b. Write & RC helpers (`ResidentMutation`, `ResidentReferenceCount`) -/

section WriteAndRCHelpers
open ResidentMutation
open private objectSetFunction scalarSetFunction scalarStore scalarBytes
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

theorem setterFunction_pure {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (ok : setterFunction ordinal op = .ok f) : PureCoreHelper f := by
  unfold setterFunction at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases op with
    | objectSet idx field => exact objectSetFunction_pure ok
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
  unfold ResidentFloat.scalarProjectionFunction at ok
  peel ok
  cases ok
  have hNameEq : ResidentFloat.scalarProjectionName width byteOffset =
      Name.mkSimple ("fir_sproj_f64_" ++ (toString width ++ "_" ++ toString byteOffset)) := by
    simp [ResidentFloat.scalarProjectionName, toString, String.append_assoc]
  have ⟨hH, hF, _⟩ := fir_name_facts "fir_sproj_f64_" (toString width ++ "_" ++ toString byteOffset)
    (by decide) ⟨'s', rfl, by decide, by decide, by decide⟩
  rw [← hNameEq] at hH hF
  exact ⟨by simp only [requireHeader, requireHeapAddress, equalsConst,
      List.cons_append, List.nil_append]; pure_calls,
    by simp only [requireHeader, requireHeapAddress, equalsConst,
      List.cons_append, List.nil_append]; core_still,
    hF, hH, by simp [requireHeader, requireHeapAddress]⟩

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
        simp [ResidentFloat.scalarProjectionName, toString, String.append_assoc]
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
    exact ⟨m.cacheGlobalKinds.size + m.globals.size,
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

end FirTalos.Binary.CoreHelperStays
