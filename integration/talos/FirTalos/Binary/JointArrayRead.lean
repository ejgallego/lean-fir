import FirTalos.Binary.JointArraySize
import FirTalos.Binary.LinkerArrayRead
import FirTalos.Binary.CoreHelperStays
import FirTalos.HostedStoreSteps

/-!
# Joint-table entries for `Array` read primitives

Builds complete, unconditional `JointTable.HelperEntry tablePrimitives tableHost` entries
(with ZERO conditions on call arguments in `covers`) for the four non-`Nat`-indexed `Array`
read primitives, and combines them with `JointFixedWidth.entry` via `HelperEntry.union`:

1. **`Array.size` (`sizeEntry`, `fixedAndSize`)**:
   Discharges the open `installs` argument of `JointArraySize.entry` and `JointArraySize.both`
   across ALL non-cache, non-tail linker steps (using `LinkerArrayRead.arraysTrustedAvailable_installs_pure`
   and `arrayRead_other_step_slots_id`, plus the checked/strict `internalizeSelected` cases).
2. **`Array.usize` (`usizeEntry`)**:
   Complete `HelperEntry` via `HelperEntry.plain`, `LinkerArrayRead.usize_helper_operation`,
   and `JointHelpers.retarget`.
3. **`Array.ugetBorrowed` (`ugetBorrowedEntry`)**:
   Complete `HelperEntry` via `HelperEntry.plain`, `LinkerArrayRead.ugetBorrowed_helper_operation`,
   and `JointHelpers.retarget` (bounds supplied directly by `Spec.Request.typed` / `Spec.provedIndex`).
4. **`Array.uget` (`ugetEntry` — owned, RC-retaining via `fir_inc_once`)**:
   Shows that `JointTable.HelperStore` (`store.writing`) ALREADY supplies
   `LinkerArrayRead.RetainingStore` with zero changes to `JointTable.lean`!
   Uses `CoreHelperStays.compiled_incrementOnce_ships`, `LinkerArrayRead.ugetOwned_helper_operation`,
   `retarget_retaining`, and `Free.stable` / `HeapRel.inc_value_with` for `MemRel true` preservation.
5. **Combined entries**: `pureEntry` (`size ∪ usize ∪ ugetBorrowed`), `entry` (`pureEntry ∪ uget`),
   and `withFixed` (`Fixed.entry ∪ entry`).

Note on `Array.getInternalBorrowed` and `Array.getInternal`:
Both take a `Nat` index and their trusted helpers unbox via `idx >>> 1`, which requires
`LargeNaturals h` (not yet carried by `JointTable.TypedCall`). Per the joint-table rule
(no condition on arguments in `covers`), those two entries await `LargeNaturals` / `HeapWF`
in `JointTable.TypedCall`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayRead

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.CompiledAbi (mapError_ok)
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerArrayRead FirTalos.Binary.LinkerStringRead
open FirTalos.Binary.CoreHelperStays
open FirTalos.ResidentArrayReads
open FirTalos.Linking.Joint
open Fir.Wasm.Emit.BinaryNames (prepare)
open private applyStep isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private CallValidation internalizeSelected rewriteInstruction checkedCalls trustedCalls functionsFor
  from Fir.Wasm.Emit.ResidentArray
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount
open private still_of_isStillList calls_of_declCalls callSite_slots_id slots_append slots_map
  slot_of_rewriter decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private array_selected_installs_mem from FirTalos.Binary.LinkerArrayRead
open private residentNumeric_extName_eq from FirTalos.Binary.LinkerNatArith
open private boundsFunctions_names_list from FirTalos.Binary.BinaryPureBridge

/-! ## Section 1: Generalized `ResidentArray.internalizeSelected` slot & helper lemmas -/

private theorem callTarget_ne_of_beq_false {a b : CallTarget} (h : (a == b) = false) : a ≠ b :=
  fun heq => by rw [heq, beq_self_eq_true] at h; cases h

private theorem array_selected_slots_any {n : Name}
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n)
    (m : FwModule) (ds : Array Name) {cv : CallValidation}
    (hCV : cv = checkedCalls ∨ cv = trustedCalls) :
    Post (fun y => Slots n (if ds.contains n then ResidentArray.externalName n else n)
      m.functions y.functions) (internalizeSelected m ds cv false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  intro out ok
  cases hAlloc : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
      m.functions.any (·.name == ResidentAllocator.recycleName) &&
      m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
  | false =>
    simp only [hAlloc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw] at ok
    cases ok
  | true =>
    simp only [hAlloc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
    cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
    | false =>
      simp only [hMem, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at ok
      cases ok
    | true =>
      simp only [hMem, ↓reduceIte] at ok
      obtain ⟨_, _, hRest1⟩ := Linker.bind_ok ok
      obtain ⟨_, _, hRest2⟩ := Linker.bind_ok hRest1
      obtain ⟨_, _, hRest3⟩ := Linker.bind_ok hRest2
      obtain ⟨_, _, hRest4⟩ := Linker.bind_ok hRest3
      obtain ⟨fs, hCS, hRest5⟩ := Linker.bind_ok hRest4
      cases hRest5
      have hCS' : Slots n n m.functions fs := by
        refine callSite_slots_id ?_ (mapError_ok hCS)
        intro y hy
        rcases hCV with rfl | rfl
        · simp [checkedCalls] at hy
        · exact hArrCS y (Array.mem_toList_iff.mpr (Array.mem_filter.mp hy).1)
      refine hCS'.trans (slots_append _ (slots_map fun f => ?_))
      refine slot_of_rewriter (φ := rewriteInstruction ds)
        (by
          constructor
          · intros; rw [rewriteInstruction]
          · intros; rw [rewriteInstruction]
          · intros; rw [rewriteInstruction]
          · intro i a b c d; cases i <;> first
              | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
              | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
              | (rw [rewriteInstruction] <;> simp))
        ?_ f
      cases hC : ds.contains n <;> rw [rewriteInstruction, hC] <;> rfl

private theorem array_selected_mem_any {n : Name} {f : FwFunction} {ds : Array Name}
    {cv : CallValidation}
    (hMemFn : f ∈ functionsFor cv)
    (hFnName : f.name = ResidentArray.externalName n)
    (hInDs : n ∈ ds.toList)
    (m out : FwModule)
    (ok : internalizeSelected m ds cv false = .ok out) :
    f ∈ out.functions := by
  unfold internalizeSelected at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  cases hAlloc : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
      m.functions.any (·.name == ResidentAllocator.recycleName) &&
      m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
  | false =>
    simp only [hAlloc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw] at ok
    cases ok
  | true =>
    simp only [hAlloc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
    cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
    | false =>
      simp only [hMem, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at ok
      cases ok
    | true =>
      simp only [hMem, ↓reduceIte] at ok
      obtain ⟨_, _, hRest1⟩ := Linker.bind_ok ok
      obtain ⟨_, _, hRest2⟩ := Linker.bind_ok hRest1
      obtain ⟨_, _, hRest3⟩ := Linker.bind_ok hRest2
      obtain ⟨_, _, hRest4⟩ := Linker.bind_ok hRest3
      obtain ⟨_, _, hRest5⟩ := Linker.bind_ok hRest4
      cases hRest5
      have hCont : (ds.map ResidentArray.externalName).contains f.name = true := by
        rw [Array.contains_iff_exists_mem_beq]
        refine ⟨f.name, ?_, beq_self_eq_true _⟩
        rw [hFnName]
        exact Array.mem_map.mpr ⟨n, Array.mem_toList_iff.mp hInDs, rfl⟩
      have hStep1 : ∀ a : Array Name, a.contains f.name = true →
          (if ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty || ds.contains `Array.mk then
            #[ResidentArray.allocateEmptyName] ++ a else a).contains f.name = true := by
        intro a ha; split
        · rw [Array.contains_iff_exists_mem_beq] at ha ⊢
          obtain ⟨x, hx, heq⟩ := ha; exact ⟨x, Array.mem_append.mpr (.inr hx), heq⟩
        · exact ha
      have hStep2 : ∀ a : Array Name, a.contains f.name = true →
          (if ds.contains `Array.toList then #[ResidentArray.allocateListConsName] ++ a else a).contains f.name = true := by
        intro a ha; split
        · rw [Array.contains_iff_exists_mem_beq] at ha ⊢
          obtain ⟨x, hx, heq⟩ := ha; exact ⟨x, Array.mem_append.mpr (.inr hx), heq⟩
        · exact ha
      have hStep3 : ∀ a : Array Name, a.contains f.name = true →
          (if ds.contains `Array.swap then a.push ResidentArray.swapElementsName else a).contains f.name = true := by
        intro a ha; split
        · rw [Array.contains_iff_exists_mem_beq] at ha ⊢
          obtain ⟨x, hx, heq⟩ := ha; exact ⟨x, Array.mem_push.mpr (.inl hx), heq⟩
        · exact ha
      exact Array.mem_append.mpr (.inr (Array.mem_filter.mpr ⟨hMemFn, hStep3 _ (hStep2 _ (hStep1 _ hCont))⟩))

private theorem sizer_calls_empty : Calls (fun _ => False) sizer.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

private theorem usizer_calls_empty : Calls (fun _ => False) ResidentArray.usizeFunction.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

private theorem borrowed_calls_empty : Calls (fun _ => False) borrowed.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

private theorem sizer_invariants : ReadHelperInvariants sizer := by
  have hName : sizer.name = trustedSizer.name := rfl
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hName ▸ trustedSize_invariants.free.1,
      Calls.imp (fun _ h => h.elim) _ sizer_calls_empty, by decide +kernel⟩,
    hName ▸ trustedSize_invariants.helper, hName ▸ trustedSize_invariants.free, by decide⟩

private theorem usizer_invariants : ReadHelperInvariants ResidentArray.usizeFunction := by
  have hName : ResidentArray.usizeFunction.name = trustedUsizer.name := rfl
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hName ▸ trustedUsize_invariants.free.1,
      Calls.imp (fun _ h => h.elim) _ usizer_calls_empty, by decide +kernel⟩,
    hName ▸ trustedUsize_invariants.helper, hName ▸ trustedUsize_invariants.free, by decide⟩

private theorem borrowed_invariants : ReadHelperInvariants borrowed := by
  have hName : borrowed.name = trustedUgetBorrowed.name := rfl
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hName ▸ trustedUgetBorrowed_invariants.free.1,
      Calls.imp (fun _ h => h.elim) _ borrowed_calls_empty, by decide +kernel⟩,
    hName ▸ trustedUgetBorrowed_invariants.helper, hName ▸ trustedUgetBorrowed_invariants.free, by decide⟩

private theorem array_selected_installs_zero_callee {F : Name → FwFunction → Prop}
    {n : Name} {f : FwFunction} {ds : Array Name} {cv : CallValidation}
    (hCV : cv = checkedCalls ∨ cv = trustedCalls)
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n)
    (hF : F n f)
    (hMemFn : f ∈ functionsFor cv)
    (hFnName : f.name = ResidentArray.externalName n)
    (hInv : ReadHelperInvariants f)
    (hEmpty : Calls (fun _ => False) f.body)
    {m out : FwModule} (ok : internalizeSelected m ds cv false = .ok out) :
    Slots n n m.functions out.functions ∨
    ∃ g, F n g ∧ Rooted out.functions g ∧ Calls (fun _ => False) g.body ∧
      Slots n g.name m.functions out.functions := by
  have hSl := array_selected_slots_any hArrCS m ds hCV out ok
  by_cases hIn : ds.contains n = true
  · right
    simp only [hIn, ↓reduceIte] at hSl
    have hInList : n ∈ ds.toList := Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hIn)
    have hMem := array_selected_mem_any hMemFn hFnName hInList m out ok
    exact ⟨f, hF, ⟨⟨f, hMem, .refl _⟩, hInv.settled, Calls.imp (fun _ h => h.elim) _ hEmpty,
      hInv.helper, hInv.real⟩, hEmpty, hFnName ▸ hSl⟩
  · left
    simp only [hIn] at hSl
    exact hSl

/-! ## Section 2: Discharging `JointArraySize.entry` & `JointArraySize.both` -/

/-- Complete `ExternalSlots.Installs` proof for `Array.size` across EVERY non-cache, non-tail
linker step (using `LinkerArrayRead.arraysTrustedAvailable_installs_pure` for
`.arraysTrustedAvailable`, `arrayRead_other_step_slots_id` for all non-array steps, and
`array_selected_installs_zero_callee` for `.arraysStrict`, `.arraysTrustedStrict`,
`.arraysAvailable`). -/
theorem arraySize_installs_all :
    ∀ s, s ≠ .cacheSets → isTailCallStep s = false → Installs ArraySize.Helper `Array.size s := by
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration `Array.size := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
  intro s hNoCache hNoTail
  by_cases h1 : s = .arraysTrustedAvailable
  · subst h1
    intro m out ok
    rcases arraysTrustedAvailable_installs_pure (.inl rfl) m out ok with slots | ⟨f, hf, root, empty, slots⟩
    · exact .inl slots
    · refine .inr ⟨f, ?_, root, empty, slots⟩
      rcases hf with ⟨_, rfl⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩
      · exact ⟨rfl, .inr rfl⟩
      · exact absurd hBad (by decide)
      · exact absurd hBad (by decide)
      · exact absurd hBad (by decide)
  by_cases h2 : s = .arraysStrict
  · subst h2
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inl rfl) hArrCS ⟨rfl, .inl rfl⟩
      (Array.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩) rfl
      sizer_invariants sizer_calls_empty (mapError_ok ok)
  by_cases h3 : s = .arraysTrustedStrict
  · subst h3
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inr rfl) hArrCS ⟨rfl, .inr rfl⟩
      (Array.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩) rfl
      trustedSize_invariants trustedSize_calls_empty (mapError_ok ok)
  by_cases h4 : s = .arraysAvailable
  · subst h4
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inl rfl) hArrCS ⟨rfl, .inl rfl⟩
      (Array.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩) rfl
      sizer_invariants sizer_calls_empty (mapError_ok ok)
  intro m out ok
  exact .inl (arrayRead_other_step_slots_id (.inl (.inl rfl)) hNoCache hNoTail h2 h3 h4 h1 ok)

/-- Complete `HelperEntry` for `Array.size`, discharging `JointArraySize.entry`'s open argument. -/
noncomputable def sizeEntry : HelperEntry tablePrimitives tableHost :=
  ArraySize.entry arraySize_installs_all

/-- Complete `HelperEntry` combining `Fixed.entry` and `ArraySize.entry`. -/
noncomputable def fixedAndSize : HelperEntry tablePrimitives tableHost :=
  ArraySize.both arraySize_installs_all

/-! ## Section 3: `Array.usize` as a complete `HelperEntry` -/

/-- Source declaration signature for `Array.usize`. -/
def UsizeTyped (m : Spec.Module) (n : Name) : Prop :=
  n = `Array.usize ∧ ∃ d attr a p, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧ d.params = #[a, p] ∧ ImpureType.ofExpr? a.type = some .erased ∧
    p.borrow = true ∧ ImpureType.ofExpr? d.type = some (.scalar .usize)

/-- Both checked and trusted forms of the `Array.usize` helper. -/
def UsizeHelper (n : Name) (f : FwFunction) : Prop :=
  n = `Array.usize ∧ (f = ResidentArray.usizeFunction ∨ f = trustedUsizer)

private theorem arrayUsize_installs_all :
    ∀ s, s ≠ .cacheSets → isTailCallStep s = false → Installs UsizeHelper `Array.usize s := by
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration `Array.usize := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
  intro s hNoCache hNoTail
  by_cases h1 : s = .arraysTrustedAvailable
  · subst h1
    intro m out ok
    rcases arraysTrustedAvailable_installs_pure (.inr (.inl rfl)) m out ok with
      slots | ⟨f, hf, root, empty, slots⟩
    · exact .inl slots
    · refine .inr ⟨f, ?_, root, empty, slots⟩
      rcases hf with ⟨hBad, _⟩ | ⟨_, rfl⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩
      · exact absurd hBad (by decide)
      · exact ⟨rfl, .inr rfl⟩
      · exact absurd hBad (by decide)
      · exact absurd hBad (by decide)
  by_cases h2 : s = .arraysStrict
  · subst h2
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inl rfl) hArrCS ⟨rfl, .inl rfl⟩
      (Array.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩) rfl
      usizer_invariants usizer_calls_empty (mapError_ok ok)
  by_cases h3 : s = .arraysTrustedStrict
  · subst h3
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inr rfl) hArrCS ⟨rfl, .inr rfl⟩
      (Array.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩) rfl
      trustedUsize_invariants trustedUsize_calls_empty (mapError_ok ok)
  by_cases h4 : s = .arraysAvailable
  · subst h4
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inl rfl) hArrCS ⟨rfl, .inl rfl⟩
      (Array.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩) rfl
      usizer_invariants usizer_calls_empty (mapError_ok ok)
  intro m out ok
  exact .inl (arrayRead_other_step_slots_id (.inl (.inr (.inl rfl))) hNoCache hNoTail h2 h3 h4 h1 ok)

theorem usize_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : UsizeTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) :
    ∃ n, ∀ w, tablePrimitives.meaning q h w = .ok (.scalar (.usize (BitVec.ofNat 32 n))) h w none := by
  obtain ⟨name, d, attr, a, p, found, ext, _, ps, erased, lent, ret⟩ := t
  obtain ⟨_, d', found', ext', params, result, io, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have pub : q.publicIO = false := io.symm.trans (prog.priv _ d found _ ext)
  have owned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found, name]; rfl
  have res : q.result = .scalar .usize := Option.some.inj (result.symm.trans ret)
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  rw [params, ps] at size each
  obtain ⟨x, y, args⟩ : ∃ x y, q.args = #[x, y] := by
    rcases eq : q.args with ⟨l⟩
    rw [eq] at size
    match l, size with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  have xs := each (a, x) (by simp [args])
  obtain ⟨ty, v, ety, chk⟩ := xs
  cases Option.some.inj (erased.symm.trans ety)
  have xnone : x.loc?.isNone = true := by
    cases x with
    | object r => cases r <;> simp [Spec.checkedValue, Spec.ensure, Spec.Value.loc?] at chk ⊢; cases chk
    | _ => rfl
  have admitted : Spec.ArgType.admits h y .array = true := by
    simp only [Spec.Request.typed, pub, name, Spec.argTypes, args, Bool.false_or, Bool.and_eq_true] at typed
    simpa [Spec.ArgType.admits] using typed.1
  obtain ⟨l, c, zs, rfl, at_, obj⟩ : ∃ l c zs, y = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .array zs := by
    unfold Spec.ArgType.admits Spec.ArgType.admits.kind at admitted
    cases y with
    | object r =>
      cases r with
      | heap l =>
        cases at_ : h[l]? with
        | none => simp [at_] at admitted
        | some c =>
          cases obj : c.object with
          | array zs => exact ⟨l, c, zs, rfl, at_, obj⟩
          | _ => simp [at_, obj] at admitted
      | _ => simp at admitted
    | _ => simp at admitted
  have alive : c.live = true := by
    obtain ⟨c', at', live'⟩ := live l (.root (v := .object (.heap l)) (by simp [args]) rfl)
    cases at_.symm.trans at'
    exact live'
  have arrFound : arrayAt h (.object (.heap l)) = some zs := by
    obtain ⟨_, _, _, _⟩ := c
    simp only at alive obj
    subst alive obj
    simp only [arrayAt, at_]
  refine ⟨zs.size, fun w => ?_⟩
  have xn : x.loc? = none := by simpa using xnone
  simp only [tablePrimitives, Contract.Primitives.select, name, show isArrayRead `Array.usize = true from rfl, ↓reduceIte]
  show arrayMeaning q h w = _
  simp [arrayMeaning, allLent, params, ps, args, xn, lent, name, readOp, find, sourceReader, arrFound,
    admits, owned, res, finish, counted]

private theorem usize_host_keeps {m : Spec.Module} {args : Array ConcreteValue} {s t : MemoryState}
    {w z : Nat} {x : ConcreteValue} {e : Option Observed}
    (ok : arrayHost m `Array.usize args s w = .ok x t z e) : t = s := by
  unfold arrayHost at ok
  split at ok; · cases ok
  split at ok; case isFalse => cases ok
  split at ok; · cases ok
  next r eq =>
  split at ok; case isFalse => cases ok
  have count : ∃ n b, r = .count n b := by
    simp only [readOp, Option.bind_some] at eq
    unfold find at eq
    split at eq
    all_goals first
      | cases eq
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq; exact ⟨_, _, rfl⟩)
      | contradiction
  obtain ⟨n, b, rfl⟩ := count
  cases b <;> simp only [arrayAnswer] at ok
  all_goals first | (split at ok <;> cases ok; rfl) | (cases ok; rfl)

theorem usize_served : Served tablePrimitives tableHost UsizeTyped where
  total w prog t wf typed live _ := let ⟨_, eq⟩ := usize_answers prog t wf typed live; ⟨_, _, eq w⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live mem vals ok := by
    have eq' : tablePrimitives.meaning q h w = arrayMeaning q h w := by
      simp only [tablePrimitives, Contract.Primitives.select, t.1, show isArrayRead `Array.usize = true from rfl, ↓reduceIte]
      rfl
    have host : tableHost m q.name args s w = arrayHost m q.name args s w := by
      simp only [tableHost, t.1, show isArrayRead `Array.usize = true from rfl, ↓reduceIte]
    rcases arrayHost_agrees m w wf live mem.heap vals with ⟨r, src, _⟩ | ⟨v', k, r, x, t', src, tgt, _, _, val, _⟩
    · rw [← eq', ok] at src; cases src
    · obtain ⟨n, known⟩ := usize_answers prog t wf typed live
      have ok' := (known w).symm.trans ok
      cases ok'
      rw [← eq', ok] at src
      cases src
      have same := usize_host_keeps (t.1 ▸ tgt)
      subst same
      exact .inr ⟨x, t', am, host.trans tgt, Nat.le_refl _, .refl _, mem, val, Nat.le_refl _, Nat.le_add_right _ _⟩

/-- Complete `HelperEntry` for `Array.usize`. -/
noncomputable def usizeEntry : HelperEntry tablePrimitives tableHost :=
  .plain (· = `Array.usize) UsizeTyped UsizeHelper
    (own := fun t => t.1)
    (names := by rintro n rfl ⟨s, eq⟩; cases eq)
    (ordinary := by
      rintro m n d attr ⟨_, d', attr', _, _, found', ext', ok, _⟩ found ext
      cases Option.some.inj (found'.symm.trans found)
      cases ext'.symm.trans ext
      exact ok)
    (free := by
      rintro n f _ ⟨_, rfl | rfl⟩
      · exact usizer_invariants.free
      · exact trustedUsize_invariants.free)
    (still := by
      rintro n f _ ⟨_, rfl | rfl⟩
      · exact usizer_invariants.still
      · exact trustedUsize_invariants.still)
    (installs := by rintro n rfl s nc light; exact arrayUsize_installs_all s nc light)
    usize_served
    (fun m tables => liveTarget m tables (arrayHost m))
    (agrees := by
      rintro m entry tables n p ⟨rfl, _⟩ args s w
      by_cases here : TypedCall m tables `Array.usize args s
      · left
        obtain ⟨q, h, am, eq, wf, _, live, mem, vals⟩ := id here
        have there : LiveCall m tables `Array.usize args s := ⟨q, h, am, eq, wf, live, mem, vals⟩
        simp only [typedTarget, here, liveTarget, there, ↓reduceIte, tableHost,
          show isArrayRead `Array.usize = true from rfl]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩)
    (operation := by
      rintro mod entry entries art hosted before n f l p ok imports
        ⟨rfl, d, attr, a, q, found, ext, core, _, _, _, ret⟩ ⟨_, row⟩
      refine usize_helper_operation row ?_
      show hosted.symbolic.imports.all usizeImport = true
      rw [imports.same]
      refine usizeImport_of_source p.accepted ok fun d' attr' found' ext' => ?_
      cases Option.some.inj (found.symm.trans found')
      cases ext.symm.trans ext'
      exact ⟨core, ret⟩)

/-! ## Section 4: `Array.ugetBorrowed` as a complete `HelperEntry` -/

/-- Source declaration signature for `Array.ugetBorrowed`. -/
def UgetBorrowedTyped (m : Spec.Module) (n : Name) : Prop :=
  n = `Array.ugetBorrowed ∧ ∃ d attr a arr idx prf, m.program.findDecl? n = some d ∧
    d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params = #[a, arr, idx, prf] ∧ ImpureType.ofExpr? a.type = some .erased ∧
    arr.borrow = true ∧ ImpureType.ofExpr? idx.type = some (.scalar .usize) ∧
    ImpureType.ofExpr? prf.type = some .erased ∧ ImpureType.ofExpr? d.type = some .tobject

/-- Both checked and trusted forms of the `Array.ugetBorrowed` helper. -/
def UgetBorrowedHelper (n : Name) (f : FwFunction) : Prop :=
  n = `Array.ugetBorrowed ∧ (f = borrowed ∨ f = trustedUgetBorrowed)

private theorem arrayUgetBorrowed_installs_all :
    ∀ s, s ≠ .cacheSets → isTailCallStep s = false → Installs UgetBorrowedHelper `Array.ugetBorrowed s := by
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration `Array.ugetBorrowed := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel)
  intro s hNoCache hNoTail
  by_cases h1 : s = .arraysTrustedAvailable
  · subst h1
    intro m out ok
    rcases arraysTrustedAvailable_installs_pure (.inr (.inr (.inl rfl))) m out ok with
      slots | ⟨f, hf, root, empty, slots⟩
    · exact .inl slots
    · refine .inr ⟨f, ?_, root, empty, slots⟩
      rcases hf with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨_, rfl⟩ | ⟨hBad, _⟩
      · exact absurd hBad (by decide)
      · exact absurd hBad (by decide)
      · exact ⟨rfl, .inr rfl⟩
      · exact absurd hBad (by decide)
  by_cases h2 : s = .arraysStrict
  · subst h2
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inl rfl) hArrCS ⟨rfl, .inl rfl⟩
      (Array.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩) rfl
      borrowed_invariants borrowed_calls_empty (mapError_ok ok)
  by_cases h3 : s = .arraysTrustedStrict
  · subst h3
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inr rfl) hArrCS ⟨rfl, .inr rfl⟩
      (Array.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩) rfl
      trustedUgetBorrowed_invariants trustedUgetBorrowed_calls_empty (mapError_ok ok)
  by_cases h4 : s = .arraysAvailable
  · subst h4
    intro m out ok
    unfold applyStep at ok; dsimp only at ok
    exact array_selected_installs_zero_callee (.inl rfl) hArrCS ⟨rfl, .inl rfl⟩
      (Array.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩) rfl
      borrowed_invariants borrowed_calls_empty (mapError_ok ok)
  intro m out ok
  exact .inl (arrayRead_other_step_slots_id (.inl (.inr (.inr (.inl rfl)))) hNoCache hNoTail h2 h3 h4 h1 ok)

/-- Common extraction of `(xs, i, v)` from `q.typed h = true` + `MemRel` for both
`Array.ugetBorrowed` and `Array.uget`. -/
private theorem uget_extract_typed {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {d : Spec.Decl} {attr : ExternAttrData}
    {a arr idx prf : Spec.Param}
    (hName : q.name = `Array.ugetBorrowed ∨ q.name = `Array.uget)
    (found : m.program.findDecl? q.name = some d) (ext : d.value = .extern attr)
    (ps : d.params = #[a, arr, idx, prf])
    (hA : ImpureType.ofExpr? a.type = some .erased)
    (hIdx : ImpureType.ofExpr? idx.type = some (.scalar .usize))
    (hPrf : ImpureType.ofExpr? prf.type = some .erased)
    (hRet : ImpureType.ofExpr? d.type = some .tobject)
    (wf : q.wellFormed m) (typed : q.typed h = true) (live : LiveArgs h q.args)
    (mem : MemRel true tables h s am) :
    ∃ (l : Spec.Location) (c : Spec.HeapCell .bits32) (xs : Array (Spec.Value .bits32))
      (iv : Spec.USizeVal .bits32) (v : Spec.Value .bits32) (x0 x3 : Spec.Value .bits32),
      q.args = #[x0, .object (.heap l), .scalar (.usize iv), x3] ∧
      x0.loc? = none ∧ x3.loc? = none ∧
      h[l]? = some c ∧ c.live = true ∧ c.object = .array xs ∧
      elementOf xs iv.toNat = some v ∧
      q.params = #[a, arr, idx, prf] ∧ q.result = .tobject ∧
      q.resultMode = (if q.name = `Array.ugetBorrowed then .borrowed else .owned) ∧
      LiveValue h v := by
  obtain ⟨_, d', found', ext', params, result, io, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have pub : q.publicIO = false := io.symm.trans (prog.priv _ d found _ ext)
  have resMode : q.resultMode = (if q.name = `Array.ugetBorrowed then .borrowed else .owned) := by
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
    obtain ⟨ty, _, ety, chk⟩ := each (p, v) hMem
    cases Option.some.inj (hE.symm.trans ety)
    cases v with
    | object r => cases r <;> simp [Spec.checkedValue, Spec.ensure, Spec.Value.loc?] at chk ⊢; cases chk
    | _ => rfl
  have hx0 : x0.loc? = none := chkErased a x0 (by simp [params, ps, hArgs]) hA
  have hx3 : x3.loc? = none := chkErased prf x3 (by simp [params, ps, hArgs]) hPrf
  obtain ⟨iv, rfl⟩ : ∃ iv : Spec.USizeVal .bits32, x2 = .scalar (.usize iv) := by
    obtain ⟨ty, _, ety, chk⟩ := each (idx, x2) (by simp [hArgs])
    cases Option.some.inj (hIdx.symm.trans ety)
    have hNot : ((ImpureType.scalar .usize == .erased) || (ImpureType.scalar .usize == .void)) = false := by decide
    unfold Spec.checkedValue Spec.ensure at chk
    simp only [hNot, Bool.false_eq_true, ↓reduceIte] at chk
    cases hM : x2.matchesType (.scalar .usize) with
    | false => rw [hM] at chk; cases chk
    | true =>
      cases x2 with
      | erased => cases hM
      | object r => cases r <;> cases hM
      | scalar sc =>
        cases sc with
        | usize u => exact ⟨u, rfl⟩
        | _ => simp only [Spec.Value.matchesType, Spec.ScalarValue.type] at hM; exact absurd hM (by decide)
  have hTyped' : Spec.ArgType.admits h x1 .array = true ∧
      Spec.inRange h [x0, x1, .scalar (.usize iv), x3] = true := by
    unfold Spec.Request.typed at typed
    have hArgT : Spec.argTypes .bits32 q.name = some [.any, .array, .any, .any] := by
      rcases hName with hN | hN <;> (rw [hN]; rfl)
    have hProved : Spec.provedIndex q.name = true := by
      rcases hName with hN | hN <;> (rw [hN]; rfl)
    rw [pub, hArgT, hProved, hArgs] at typed
    simp only [Bool.false_or, Bool.and_eq_true, Bool.not_true, List.zip_cons_cons,
      List.all_cons] at typed
    exact ⟨typed.1.2.2.1, typed.2⟩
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
  cases c with
  | mk objC rcC persC frzC liveC =>
    simp only at obj alive
    subst obj; subst alive
    have hLt : iv.toNat < xs.size := by
      have hR := hTyped'.2
      simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, at_, decide_eq_true_eq] at hR
      exact hR
    have hAtElem : xs[iv.toNat]? = some (xs[iv.toNat]'hLt) := Array.getElem?_eq_getElem hLt
    have hElemWord : (xs[iv.toNat]'hLt).matchesType .tobject = true := by
      obtain ⟨addr, _, _, hdr, _, _, _, rel⟩ := mem.heap.live l _ at_ rfl
      unfold ObjectRel at rel
      obtain ⟨_, _, _, _, _, _, words⟩ := rel
      obtain ⟨w, _, val⟩ := words iv.toNat _ hAtElem
      generalize xs[iv.toNat]'hLt = elem at val ⊢
      cases val <;> rfl
    have hElemOf : elementOf xs iv.toNat = some (xs[iv.toNat]'hLt) := by
      simp [elementOf, hAtElem, hElemWord]
    have hLiveV : LiveValue h (xs[iv.toNat]'hLt) := by
      intro k hLoc
      have hRoot : Spec.Reachable h q.args l := .root (v := .object (.heap l)) (by simp [hArgs]) rfl
      have hField : Spec.Reachable h q.args k :=
        .field hRoot at_ rfl (Array.getElem_mem hLt) hLoc
      exact live k hField
    exact ⟨l, _, xs, iv, xs[iv.toNat]'hLt, x0, x3, hArgs, hx0, hx3, at_, rfl, rfl, hElemOf,
      params.trans ps, res, resMode, hLiveV⟩

theorem ugetBorrowed_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap}
    (t : UgetBorrowedTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am) :
    ∃ v, ∀ w, tablePrimitives.meaning q h w = .ok v h w none := by
  obtain ⟨name, d, attr, a, arr, idx, prf, found, ext, _, ps, hA, hArr, hIdx, hPrf, hRet⟩ := t
  obtain ⟨l, c, xs, iv, v, x0, x3, hArgs, hx0, hx3, at_, alive, obj, hElemOf,
    hPs, hRes, hMode, _⟩ :=
    uget_extract_typed prog (.inl name) found ext ps hA hIdx hPrf hRet wf typed live mem
  have arrFound : arrayAt h (.object (.heap l)) = some xs := by
    obtain ⟨_, _, _, _⟩ := c; simp only at alive obj; subst alive obj; simp only [arrayAt, at_]
  refine ⟨v, fun w => ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, name,
    show isArrayRead `Array.ugetBorrowed = true from rfl, ↓reduceIte]
  show arrayMeaning q h w = _
  have hx2 : (Spec.Value.scalar (.usize iv) : Spec.Value .bits32).loc? = none := rfl
  simp [arrayMeaning, allLent, hPs, hArgs, hx0, hx2, hx3, hArr, name, readOp, find,
    sourceReader, arrFound, content, position, admits, hMode, hRes, finish]
  rw [hElemOf]; rfl

private theorem ugetBorrowed_host_keeps {m : Spec.Module} {args : Array ConcreteValue}
    {s t : MemoryState} {w z : Nat} {x : ConcreteValue} {e : Option Observed}
    (ok : arrayHost m `Array.ugetBorrowed args s w = .ok x t z e) : t = s := by
  unfold arrayHost at ok
  split at ok; · cases ok
  split at ok; case isFalse => cases ok
  split at ok; · cases ok
  next d _ _ _ r eq =>
  split at ok; case isFalse => cases ok
  have item : ∃ v rep, r = .item true v rep := by
    rw [show readOp `Array.ugetBorrowed = some (.get true) from rfl] at eq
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

theorem ugetBorrowed_served : Served tablePrimitives tableHost UgetBorrowedTyped where
  total w prog t wf typed live mem :=
    let ⟨_, eq⟩ := ugetBorrowed_answers prog t wf typed live mem; ⟨_, _, eq w⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live mem vals ok := by
    have eq' : tablePrimitives.meaning q h w = arrayMeaning q h w := by
      simp only [tablePrimitives, Contract.Primitives.select, t.1,
        show isArrayRead `Array.ugetBorrowed = true from rfl, ↓reduceIte]
      rfl
    have host : tableHost m q.name args s w = arrayHost m q.name args s w := by
      simp only [tableHost, t.1, show isArrayRead `Array.ugetBorrowed = true from rfl, ↓reduceIte]
    rcases arrayHost_agrees m w wf live mem.heap vals with
      ⟨r, src, _⟩ | ⟨v', k, r, x, t', src, tgt, _, _, val, _⟩
    · rw [← eq', ok] at src; cases src
    · obtain ⟨v0, known⟩ := ugetBorrowed_answers prog t wf typed live mem
      have ok' := (known w).symm.trans ok
      cases ok'
      rw [← eq', ok] at src
      cases src
      have same := ugetBorrowed_host_keeps (t.1 ▸ tgt)
      subst same
      exact .inr ⟨x, t', am, host.trans tgt, Nat.le_refl _, .refl _, mem, val, Nat.le_refl _, Nat.le_add_right _ _⟩

/-- Complete `HelperEntry` for `Array.ugetBorrowed`. -/
noncomputable def ugetBorrowedEntry : HelperEntry tablePrimitives tableHost :=
  .plain (· = `Array.ugetBorrowed) UgetBorrowedTyped UgetBorrowedHelper
    (own := fun t => t.1)
    (names := by rintro n rfl ⟨s, eq⟩; cases eq)
    (ordinary := by
      rintro m n d attr ⟨_, d', attr', _, _, _, _, found', ext', ok, _⟩ found ext
      cases Option.some.inj (found'.symm.trans found)
      cases ext'.symm.trans ext
      exact ok)
    (free := by
      rintro n f _ ⟨_, rfl | rfl⟩
      · exact borrowed_invariants.free
      · exact trustedUgetBorrowed_invariants.free)
    (still := by
      rintro n f _ ⟨_, rfl | rfl⟩
      · exact borrowed_invariants.still
      · exact trustedUgetBorrowed_invariants.still)
    (installs := by rintro n rfl s nc light; exact arrayUgetBorrowed_installs_all s nc light)
    ugetBorrowed_served
    (fun m tables => liveTarget m tables (arrayHost m))
    (agrees := by
      rintro m entry tables n p ⟨rfl, _⟩ args s w
      by_cases here : TypedCall m tables `Array.ugetBorrowed args s
      · left
        obtain ⟨q, h, am, eq, wf, _, live, mem, vals⟩ := id here
        have there : LiveCall m tables `Array.ugetBorrowed args s := ⟨q, h, am, eq, wf, live, mem, vals⟩
        simp only [typedTarget, here, liveTarget, there, ↓reduceIte, tableHost,
          show isArrayRead `Array.ugetBorrowed = true from rfl]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩)
    (operation := by
      rintro mod entry entries art hosted before n f l p ok imports
        ⟨rfl, d, attr, a, arr, idx, prf, found, ext, core, ps, _, _, hIdx, _, ret⟩ ⟨_, row⟩
      refine ugetBorrowed_helper_operation row ?_ ?_
      · intro d' found'
        cases Option.some.inj (found.symm.trans found')
        simp [ps, paramType, hIdx]
      · show hosted.symbolic.imports.all ugetBorrowedImport = true
        rw [imports.same]
        refine ugetBorrowedImport_of_source p.accepted ok fun d' attr' found' ext' => ?_
        cases Option.some.inj (found.symm.trans found')
        cases ext.symm.trans ext'
        exact ⟨core, ret⟩)

/-! ## Section 5: `Array.uget` (owned, RC-retaining via `fir_inc_once`) as a complete `HelperEntry` -/

/-- `JointTable.HelperStore` already carries `writing : Writing R ends start g`, which directly
provides `LinkerArrayRead.RetainingStore` with zero changes to `JointTable.lean`! -/
theorem _root_.FirTalos.Linking.Joint.HelperStore.retaining {V : Type} {tgt : TargetOracle}
    {n : Wasm.Module} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store Host → Prop}
    (store : HelperStore tgt n start g dispatch descriptors R view full ends) :
    RetainingStore tgt start g R ends where
  toScalarStore := store.scalar
  base := store.writing.base
  replace := store.writing.replace

/-- Retarget a `RetainingHelperOperation` from a family target `one` to the table target `all`
whenever `AgreesAt one all n` holds (exact analogue of `JointHelpers.retarget` for RC-retaining
helpers). -/
theorem retarget_retaining {one all : TargetOracle} {art : BinaryArtifact} {hosted : HostedArtifact}
    {n : Name} {l : Nat} {helper : FwFunction} (agrees : AgreesAt one all n)
    (op : RetainingHelperOperation art hosted one n l helper) :
    RetainingHelperOperation art hosted all n l helper := by
  intro rows decoded hosts d sym resolved imp srcImp srcAt impAt key i inc actual incActual
    adapted incAdapted same hAdapt hFunc incIdx incSame incAdapt incFunc g heap R ends store V view full z
  obtain ⟨types, kind?, host, -, -, -, hostAt, fn⟩ := Concrete.resolveHostsIn_external_at resolved srcAt key
  have at_ : hosts.env.funcs[l]? = some host.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
  have row : ∃ o : ExternalOperation, o.name = n ∧
      (host.function = externalVoidFn o ∨ ∃ k, host.function = externalFn o k) := by
    cases kind? with
    | none => exact ⟨_, rfl, .inl fn⟩
    | some k => exact ⟨_, rfl, .inr ⟨k, fn⟩⟩
  obtain ⟨o, rfl, row⟩ := row
  let R' (N : Nat) (a : Store Host) (b : Store Unit) : Prop :=
    a.host.externals = hostedServices.externals one ∧ StoreView (linkedReportFinish art.linked) g a b ∧
    a.host.failure? = none ∧ N ≤ a.host.runtime.trace.size ∧
    (R (withTarget all a) b ∨ ∃ idx e, N ≤ idx ∧ a.host.runtime.trace[idx]? = some e ∧
      ¬ (hostedServices.observe one e = none → hostedServices.observe all e = none))
  have store' (N : Nat) : RetainingStore one (linkedReportFinish art.linked) g (R' N)
      (fun a => ends (withTarget all a)) := {
    pinned := fun r => r.1
    memory := fun r => r.2.1
    clear := fun r => r.2.2.1
    exhausted := fun a h => show HostedExhausted (withTarget all a) from store.exhausted _ h
    silent := by
      rintro a b e ⟨pin, mem, clean, size, h⟩ hidden
      refine ⟨pin, ⟨mem.memory, mem.lists, mem.frontier⟩, rfl, ?_, ?_⟩
      · show N ≤ (a.host.runtime.trace.push e).size
        simp; omega
      · rcases h with h | ⟨idx, e', le, at', no⟩
        · by_cases ok : hostedServices.observe one e = none → hostedServices.observe all e = none
          · exact .inl (store.silent h (ok hidden))
          · exact .inr ⟨_, e, size, by simp [replaceRuntime], ok⟩
        · refine .inr ⟨idx, e', le, ?_, no⟩
          show (a.host.runtime.trace.push e)[idx]? = some e'
          have lt := (Array.getElem?_eq_some_iff.mp at').1
          rw [Array.getElem?_push_lt lt]
          exact (Array.getElem?_eq_getElem lt).symm.trans at'
    base := store.base
    replace := by
      rintro a b s' mem ⟨pin, _, clean, size, h⟩ quiet view'
      refine ⟨pin, view', rfl, size, ?_⟩
      rcases h with h | ⟨idx, e', le, at', no⟩
      · left
        have hEq : withTarget all (replaceHeap a s') = replaceHeap (withTarget all a) s' := by
          cases a; rfl
        rw [hEq]
        exact store.replace h quiet ⟨view'.memory, view'.lists, view'.frontier⟩
      · exact .inr ⟨idx, e', le, at', no⟩ }
  have begin_ {a b} (rel : R a b) : R' a.host.runtime.trace.size (withTarget one a) b :=
    ⟨rfl, ⟨(store.memory rel).memory, (store.memory rel).lists, (store.memory rel).frontier⟩,
      show a.host.failure? = none from store.clear rel, Nat.le_refl _,
      .inl (by rw [withTarget_twice, withTarget_self (store.pinned rel)]; exact rel)⟩
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    have old := op d sym resolved srcImp srcAt impAt key same hAdapt hFunc incIdx incSame incAdapt incFunc
      heap (store' a.host.runtime.trace.size) (V := V) (view := view) (full := full) (z := z)
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, impAt, at_] at run
      cases inv : host.function.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run
        cases run
        obtain ⟨inv', pin', e, trace, see⟩ :=
          (AgreesOn.invoke (fun args w => agrees args a.host.runtime.heap w) row (store.pinned rel) _).1 _ _ inv
        have run' : execOne (fuel + 1) hosted.adapted.wasmModule (withTarget one a) s (.call l) hosts.env =
            .Fallthrough (withTarget one a')
              { s with values := vs.take imp.results.length ++ s.values.drop imp.params.length } := by
          rw [FirTalos.ExecSteps.execOne_call_eq]
          simp only [Wasm.run, impAt, at_, inv']
        rcases old.returns (begin_ rel) more run' with ⟨b', t', ⟨_, _, _, _, h⟩, more', walk⟩ | out
        · refine .inl ⟨b', t', ?_, more', walk⟩
          rcases h with h | ⟨idx, e', le, at', no⟩
          · rwa [withTarget_twice, withTarget_self pin'] at h
          · have at' : a'.host.runtime.trace[idx]? = some e' := at'
            rw [trace] at at'
            have lt := (Array.getElem?_eq_some_iff.mp at').1
            simp at lt
            have : idx = a.host.runtime.trace.size := by omega
            subst this
            simp at at'
            subst at'
            exact absurd see no
        · exact .inr out
  · intro a a' b s t fuel msg rel more run ended
    have old := op d sym resolved srcImp srcAt impAt key same hAdapt hFunc incIdx incSame incAdapt incFunc
      heap (store' a.host.runtime.trace.size) (V := V) (view := view) (full := full) (z := z)
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, impAt, at_] at run
      cases inv : host.function.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run
        cases run
        obtain ⟨inv', pin'⟩ :=
          (AgreesOn.invoke (fun args w => agrees args a.host.runtime.heap w) row (store.pinned rel) _).2 _ _ inv (store.exhausted _ ended)
        have run' : execOne (fuel + 1) hosted.adapted.wasmModule (withTarget one a) s (.call l) hosts.env =
            .Trap (withTarget one a') msg := by
          rw [FirTalos.ExecSteps.execOne_call_eq]
          simp only [Wasm.run, impAt, at_, inv']
        exact old.traps (begin_ rel) more run' (by rw [withTarget_twice, withTarget_self pin']; exact ended)

/-- Source declaration signature for `Array.uget` (owned). -/
def UgetTyped (m : Spec.Module) (n : Name) : Prop :=
  n = `Array.uget ∧ ∃ d attr a arr idx prf, m.program.findDecl? n = some d ∧
    d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params = #[a, arr, idx, prf] ∧ ImpureType.ofExpr? a.type = some .erased ∧
    arr.borrow = true ∧ ImpureType.ofExpr? idx.type = some (.scalar .usize) ∧
    ImpureType.ofExpr? prf.type = some .erased ∧ ImpureType.ofExpr? d.type = some .tobject

/-- Step invariant asserting that no checked/strict array step remains in the step list
(satisfied by `closedApplicationAvailablePolicy`, which only contains `.arraysTrustedAvailable`). -/
def NoOtherArraySteps : StepInv := fun _ ss _ =>
  ∀ s ∈ ss, s ≠ .arraysStrict ∧ s ≠ .arraysTrustedStrict ∧ s ≠ .arraysAvailable

theorem noOtherArraySteps_planInvariant (source : FwModule) :
    PlanInvariant (NoOtherArraySteps source) where
  probe h := h
  step _ h _ s hs := h s (List.mem_cons_of_mem _ hs)
  tails _ _ h s hs := h s (List.mem_cons_of_mem _ hs)
  plan _ h _ s hs := h s (List.mem_append_right _ hs)

theorem noOtherArraySteps_start {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (_ : compileBinaryArtifact program entries = .ok art)
    (_ : ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d))
    (_ : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    NoOtherArraySteps (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s := by
  intro step hMem
  have hL : step ∈ (ResidentLinker.availableCommonSteps (prepare art.source)).toList ∨
      step ∈ ResidentLinker.closedApplicationFamilySteps.toList := by
    change step ∈ (ResidentLinker.availableCommonSteps (prepare art.source) ++
      ResidentLinker.closedApplicationFamilySteps).toList at hMem
    rw [Array.toList_append] at hMem
    exact List.mem_append.mp hMem
  have hNe : ∀ a b : ResidentLinker.Step, (a != b) = true → a ≠ b := by
    intro a b h heq; subst heq; cases a <;> cases h
  rcases hL with hC | hF
  · have hInCommon : step ∈ ResidentLinker.commonSteps.toList := by
      unfold ResidentLinker.availableCommonSteps at hC
      exact Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
    have hCheck : ResidentLinker.commonSteps.all (fun st =>
        st != .arraysStrict && st != .arraysTrustedStrict && st != .arraysAvailable) = true := by
      decide +kernel
    have hRes := Array.all_eq_true_iff_forall_mem.mp hCheck step (Array.mem_toList_iff.mp hInCommon)
    simp only [Bool.and_eq_true] at hRes
    exact ⟨hNe _ _ hRes.1.1, hNe _ _ hRes.1.2, hNe _ _ hRes.2⟩
  · have hCheck : ResidentLinker.closedApplicationFamilySteps.all (fun st =>
        st != .arraysStrict && st != .arraysTrustedStrict && st != .arraysAvailable) = true := by
      decide +kernel
    have hRes := Array.all_eq_true_iff_forall_mem.mp hCheck step (Array.mem_toList_iff.mp hF)
    simp only [Bool.and_eq_true] at hRes
    exact ⟨hNe _ _ hRes.1.1, hNe _ _ hRes.1.2, hNe _ _ hRes.2⟩

theorem uget_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap}
    (t : UgetTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am) :
    ∃ v h', v.matchesType .tobject = true ∧ Spec.retains h v 1 true = .ok h' ∧
      ∀ w, tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨name, d, attr, a, arr, idx, prf, found, ext, _, ps, hA, hArr, hIdx, hPrf, hRet⟩ := t
  obtain ⟨l, c, xs, iv, v, x0, x3, hArgs, hx0, hx3, at_, alive, obj, hElemOf,
    hPs, hRes, hMode, hLiveV⟩ :=
    uget_extract_typed prog (.inr name) found ext ps hA hIdx hPrf hRet wf typed live mem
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
    show isArrayRead `Array.uget = true from rfl, ↓reduceIte]
  show arrayMeaning q h w = _
  have hx2 : (Spec.Value.scalar (.usize iv) : Spec.Value .bits32).loc? = none := rfl
  simp [arrayMeaning, allLent, hPs, hArgs, hx0, hx2, hx3, hArr, name, readOp, find,
    sourceReader, arrFound, content, position, admits, hMode, hRes, finish]
  rw [hElemOf]
  simp [hRetOk]

private theorem uget_host_inc {m : Spec.Module} {args : Array ConcreteValue}
    {s t : MemoryState} {w z : Nat} {x : ConcreteValue} {e : Option Observed}
    (ok : arrayHost m `Array.uget args s w = .ok x t z e) :
    ∃ a : Word32, x = .word32 a ∧ incrementReference s a 1 true = .ok t ∧ t.released = s.released := by
  unfold arrayHost at ok
  split at ok; · cases ok
  split at ok; case isFalse => cases ok
  split at ok; · cases ok
  next d _ _ _ r eq =>
  split at ok; case isFalse => cases ok
  have item : ∃ v rep, r = .item false v rep := by
    rw [show readOp `Array.uget = some (.get false) from rfl] at eq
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

theorem uget_served : Served tablePrimitives tableHost UgetTyped where
  total w prog t wf typed live mem :=
    let ⟨_, _, _, _, eq⟩ := uget_answers prog t wf typed live mem; ⟨_, _, eq w⟩
  related {m entry tables q h h' s am args w v} prog t wf typed live mem vals ok := by
    have eq' : tablePrimitives.meaning q h w = arrayMeaning q h w := by
      simp only [tablePrimitives, Contract.Primitives.select, t.1,
        show isArrayRead `Array.uget = true from rfl, ↓reduceIte]
      rfl
    have host : tableHost m q.name args s w = arrayHost m q.name args s w := by
      simp only [tableHost, t.1, show isArrayRead `Array.uget = true from rfl, ↓reduceIte]
    rcases arrayHost_agrees m w wf live mem.heap vals with
      ⟨r, src, _⟩ | ⟨v', k, r, x, t', src, tgt, hSz, hHeap', hVal, hCur, hBytes⟩
    · rw [← eq', ok] at src; cases src
    · obtain ⟨v0, h0, hWord, hRetOk, known⟩ := uget_answers prog t wf typed live mem
      have ok' := (known w).symm.trans ok
      cases ok'
      rw [← eq', ok] at src
      cases src
      obtain ⟨a, rfl, hInc, hRelEq⟩ := uget_host_inc (t.1 ▸ tgt)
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

/-- Linker installation for `Array.uget` (`trustedUgetOwned`) under `NoOtherArraySteps`. -/
def ugetInstalled : HelperInstalled (fun t => t = .declaration `Array.uget)
    (fun _ t p fs => t = .declaration `Array.uget ∧
      p = [.call (.declaration trustedUgetOwned.name)] ∧ fs = [trustedUgetOwned]) :=
  .of_steps NoOtherArraySteps (fun _ _ _ => True) noOtherArraySteps_planInvariant (fun _ => .any)
    (fun ok install front => ⟨noOtherArraySteps_start ok install front, trivial⟩)
    (by
      rintro source _ rfl s nc light ss m out ready run
      obtain ⟨hNo1, hNo2, hNo3⟩ := ready s (List.mem_cons_self ..)
      by_cases h4 : s = .arraysTrustedAvailable
      · subst h4
        rcases arraysTrustedAvailable_installs_owned (.inl rfl) run with
          slots | ⟨f, hf, root, _, slots⟩
        · refine ⟨_, .inl rfl, fun i g at_ cells => ?_⟩
          obtain ⟨k, there, slot⟩ := slots i g at_
          exact ⟨k, there, (slot cells).2⟩
        · have hEqF : f = trustedUgetOwned := by
            rcases hf with ⟨_, rfl⟩ | ⟨hBad, _⟩
            · rfl
            · exact absurd hBad (by decide)
          subst hEqF
          refine ⟨_, .inr ⟨[trustedUgetOwned], ⟨rfl, rfl, rfl⟩, by simpa using root, ?_⟩,
            fun i g at_ cells => ?_⟩
          · simp [Calls, CallsOne]
          · obtain ⟨k, there, slot⟩ := slots i g at_
            exact ⟨k, there, (slot cells).2⟩
      · have slots := arrayRead_other_step_slots_id (.inr (.inl rfl)) nc light hNo1 hNo2 hNo3 h4 run
        refine ⟨_, .inl rfl, fun i g at_ cells => ?_⟩
        obtain ⟨k, there, slot⟩ := slots i g at_
        exact ⟨k, there, (slot cells).2⟩)
    (by
      rintro source t p fs x _ ⟨_, _, rfl⟩ _ there
      exact there trustedUgetOwned rfl)

/-- Complete `HelperEntry` for owned `Array.uget` (RC-retaining via `fir_inc_once`), with zero
conditions on call arguments and zero changes to `JointTable.lean`! -/
noncomputable def ugetEntry : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ UgetTyped m n
  owns t := t = .declaration `Array.uget
  owned := fun ⟨_, eq, t⟩ => eq.trans (congrArg CallTarget.declaration t.1)
  make _ t p fs := t = .declaration `Array.uget ∧
    p = [.call (.declaration trustedUgetOwned.name)] ∧ fs = [trustedUgetOwned]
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
    exact trustedUgetOwned_invariants.free
  falls := by
    rintro _ _ _ _ ⟨_, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact uget_served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact uget_served.related p t }
  installed := ugetInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, typed⟩ := covered
    have hNm : nm = `Array.uget := typed.1
    subst hNm
    have key : row.key = .external `Array.uget := by
      have eq' : targetOf art.source row = .declaration `Array.uget := eq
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
    obtain ⟨_, there, move⟩ := moved trustedUgetOwned (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move trustedUgetOwned_invariants.still) idx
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
    have hAgrees : AgreesAt (liveTarget mod tables (arrayHost mod))
        (typedTarget mod tables (tableHost mod)) `Array.uget := by
      intro args s w
      by_cases here : TypedCall mod tables `Array.uget args s
      · left
        obtain ⟨q, h, am, eq', wf, _, live, mem, vals⟩ := id here
        have there : LiveCall mod tables `Array.uget args s := ⟨q, h, am, eq', wf, live, mem, vals⟩
        simp only [typedTarget, here, liveTarget, there, ↓reduceIte, tableHost,
          show isArrayRead `Array.uget = true from rfl]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩
    obtain ⟨_, dDecl, attr, a, arr, idxP, prf, found, ext, core, ps, _, _, hIdx, _, ret⟩ := typed
    have hOp : RetainingHelperOperation (seen art hosted) hosted
        (liveTarget mod tables (arrayHost mod)) `Array.uget l trustedUgetOwned := by
      refine ugetOwned_helper_operation (.inr rfl) ?_ ?_
      · intro d' found'
        cases Option.some.inj (found.symm.trans found')
        simp [ps, paramType, hIdx]
      · show hosted.symbolic.imports.all ugetOwnedImport = true
        rw [site.imports.same]
        refine ugetOwnedImport_of_source site.program.accepted site.compiled fun d' attr' found' ext' => ?_
        cases Option.some.inj (found.symm.trans found')
        cases ext.symm.trans ext'
        exact ⟨core, ret⟩
    exact retarget_retaining hAgrees hOp site.bytes rfl site.resolved row orig at_ key
      same adapt func hIncIdx incSame incAdapt incFunc site.frontier store.retaining

/-! ## Section 6: Combined joint entries via `HelperEntry.union` -/

/-- All three zero-callee pure `Array` read entries (`Array.size`, `Array.usize`, `Array.ugetBorrowed`). -/
noncomputable def pureEntry : HelperEntry tablePrimitives tableHost :=
  (sizeEntry.union usizeEntry (by
    intro t h1 h2
    change ∃ n, t = .declaration n ∧ n = `Array.size at h1
    change ∃ n, t = .declaration n ∧ n = `Array.usize at h2
    obtain ⟨_, rfl, rfl⟩ := h1
    obtain ⟨_, eq, h⟩ := h2
    cases eq; exact absurd h (by decide))).union
  ugetBorrowedEntry (by
    intro t h1 h2
    change (∃ n, t = .declaration n ∧ n = `Array.size) ∨ (∃ n, t = .declaration n ∧ n = `Array.usize) at h1
    change ∃ n, t = .declaration n ∧ n = `Array.ugetBorrowed at h2
    obtain ⟨_, eq, h⟩ := h2
    rcases h1 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> (cases eq; exact absurd h (by decide)))

/-- All four non-`Nat`-indexed `Array` read entries (`Array.size`, `Array.usize`,
`Array.ugetBorrowed`, and owned RC-retaining `Array.uget`). -/
noncomputable def entry : HelperEntry tablePrimitives tableHost :=
  pureEntry.union ugetEntry (by
    intro t h1 h2
    change ((∃ n, t = .declaration n ∧ n = `Array.size) ∨ (∃ n, t = .declaration n ∧ n = `Array.usize)) ∨
      (∃ n, t = .declaration n ∧ n = `Array.ugetBorrowed) at h1
    change t = .declaration `Array.uget at h2
    rcases h1 with (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) | ⟨_, rfl, rfl⟩ <;>
      exact absurd (CallTarget.declaration.inj h2) (by decide))

/-- `Fixed.entry` combined with all four `Array` read entries (`size`, `usize`, `ugetBorrowed`, `uget`). -/
noncomputable def withFixed : HelperEntry tablePrimitives tableHost :=
  Fixed.entry.union entry (by
    intro t h1 h2
    change ∃ n, t = .declaration n ∧ SupportedWidth n at h1
    change (((∃ n, t = .declaration n ∧ n = `Array.size) ∨ (∃ n, t = .declaration n ∧ n = `Array.usize)) ∨
      (∃ n, t = .declaration n ∧ n = `Array.ugetBorrowed)) ∨ t = .declaration `Array.uget at h2
    obtain ⟨n, rfl, supp⟩ := h1
    rcases h2 with ((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | h
    · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
    · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
    · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
    · cases h; exact absurd (Fixed.not_read supp.1) (by decide))

end FirTalos.Linking.Joint.ArrayRead
