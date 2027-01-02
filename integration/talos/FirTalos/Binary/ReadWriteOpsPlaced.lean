module

public import FirTalos.Binary.IncrementPlaced
public import FirTalos.ResidentUnbox
public import Fir.Wasm.InstructionLaws
import all Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Emit.ResidentCallSite
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentMutation
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentReferenceCount
import all Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentString
import all Fir.Wasm.Emit.ResidentArray
import all FirTalos.Binary.HelperStays

/-!
# The code for read, mutation, tag-setter, unbox, and delete runtime operations

Following `DecrementPlaced` and `IncrementPlaced`, this module proves
`OperationCode.Does`, `Known`, `Settled`, `Still` (`regl ρ f.body = f.body`),
`Free`, `isHelper`, `f.body ≠ []`, and `Falls` for read, write, and other
non-allocating core runtime operations, then combines them with
`IncrementPlaced.Increments` and `DecrementPlaced.Decrements` via `Known.or`
so all **13** non-allocating core operations share ONE `(c, ρ)`:

1. `.getTag` (`.getTag` step — inline call-site rewrite calling `fir_getTag`)
2. `.isShared` (`.isShared` step)
3. `.objectProj` (`.readProjections` step)
4. `.usizeProj` (`.readProjections` step)
5. `.scalarProj` (`.readProjections` step, plus `.floatStrict`/`.floatAvailable`
   when `kind = .float`)
6. `.unbox` (`.scalarBoxesAvailable` for `uint8`/`uint16`/`uint32`/`uint64`/`usize`,
   `.floatStrict`/`.floatAvailable` for `float32`/`float`,
   `.stringOperations`/`.stringOperationsAvailable` for `.unbox .uint32`,
   `.byteArraysAvailable`/`.byteArraysTrustedAvailable` for `.unbox .uint8`)
7. `.objectSet` (`.setters` step)
8. `.usizeSet` (`.setters` step)
9. `.scalarSet` (`.setters` step)
10. `.setTag` (`.tagSetters` step)
11. `.delete` (`.releases` step, alongside `.dec`)
(+ 12. `.inc` from `IncrementPlaced`, 13. `.dec 1` from `DecrementPlaced`)
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace FirTalos.Binary.HelperStays

open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code bind_ok regl reglOne Free Placed Front Falls flows flowsOne)
open FirTalos.ResidentUnbox (emittedFunction)

open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

/-! ## 0. Shared helper lemmas -/

section SharedHelpers

private theorem fvarId_eq_of_beq {a b : FVarId} (h : (a == b) = true) : a = b := by
  haveI := Fir.LeanIR.CoreBodies.fvarId_lawfulBEq
  exact eq_of_beq h

private theorem pair_fvar_abi_eq_of_beq {a b : FVarId × AbiKind} (h : (a == b) = true) : a = b := by
  cases a; cases b
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact Prod.ext (fvarId_eq_of_beq h1) (beq_iff_eq.mp h2)

private theorem array_eq_of_beq {α : Type} [BEq α] (hLaw : ∀ {x y : α}, (x == y) = true → x = y)
    {a b : Array α} (h : (a == b) = true) : a = b := by
  have hL : ∀ {xs ys : List α}, (xs == ys) = true → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys hy; cases ys <;> simp_all
    | cons x xs ih =>
      intro ys hy
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hy
        rw [hLaw h1, ih h2]
  have hList : (a.toList == b.toList) = true := by
    simpa [Array.beq_eq_decide, Array.isEqv_eq_decide, List.beq_eq_decide] using h
  exact Array.ext' (hL hList)

private theorem function_eq_of_beq {a b : Function} (h : (a == b) = true) : a = b := by
  rcases a with ⟨n1, p1, r1, l1, b1⟩
  rcases b with ⟨n2, p2, r2, l2, b2⟩
  change (n1 == n2 && (p1 == p2 && (r1 == r2 && (l1 == l2 && b1 == b2)))) = true at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hName, hParams, hResults, hLocals, hBody⟩
  congr 1
  · exact beq_iff_eq.mp hName
  · exact array_eq_of_beq pair_fvar_abi_eq_of_beq hParams
  · exact array_eq_of_beq (fun h => beq_iff_eq.mp h) hResults
  · exact array_eq_of_beq pair_fvar_abi_eq_of_beq hLocals
  · exact beq_iff_eq.mp hBody

theorem under_append (pre tail : String) :
    Under pre (Name.mkSimple (pre ++ tail)) = true := by
  show pre.toList.isPrefixOf (String.toList (pre ++ tail)) = true
  rw [List.isPrefixOf_iff_prefix, String.toList_append]
  exact ⟨tail.toList, rfl⟩

theorem settled_of_silent {f : Function}
    (hName : f.name ≠ ResidentAllocator.rewindName)
    (hNo : Calls (fun _ => False) f.body) : Settled f where
  name := hName
  calls := hNo.imp (fun _ h => h.elim) _
  tail := silent_open hNo

theorem rooted_of_silent {a : Array Function} {f : Function}
    (hMem : f ∈ a)
    (hNo : Calls (fun _ => False) f.body)
    (hHelp : isHelper f.name = true)
    (hName : f.name ≠ ResidentAllocator.rewindName)
    (hReal : f.body ≠ []) : Rooted a f where
  here := ⟨f, hMem, .refl f⟩
  settled := settled_of_silent hName hNo
  calls := hNo.imp (fun _ h => h.elim) _
  helper := hHelp
  real := hReal

theorem moved_same_of_still {ρ : Nat → Nat} {f g : Function}
    (hM : Moved ρ f g) (hS : Still f.body) : Same f g where
  name := hM.name
  params := hM.params
  results := hM.results
  locals := hM.locals
  body := hM.body.trans (hS ρ)

mutual
/-- An instruction list contains no `globalGet`/`globalSet` instructions. -/
def NoGlobals : List Instruction → Prop
  | [] => True
  | i :: is => NoGlobalsOne i ∧ NoGlobals is
termination_by p => sizeOf p

def NoGlobalsOne : Instruction → Prop
  | .globalGet _ _ | .globalSet _ _ => False
  | .block _ b | .loop _ b => NoGlobals b
  | .ifElse a b => NoGlobals a ∧ NoGlobals b
  | _ => True
termination_by i => sizeOf i
end

mutual
theorem still_of_noGlobals : ∀ p : List Instruction, NoGlobals p → Still p
  | [], _, ρ => by rw [regl]
  | i :: is, h, ρ => by
    rw [NoGlobals] at h
    rw [regl, stillOne_of_noGlobals i h.1 ρ, still_of_noGlobals is h.2 ρ]
termination_by p => sizeOf p

theorem stillOne_of_noGlobals : ∀ i : Instruction, NoGlobalsOne i → ∀ ρ, reglOne ρ i = i
  | i, h, ρ => by
    cases i with
    | globalGet _ _ => rw [NoGlobalsOne] at h; exact h.elim
    | globalSet _ _ => rw [NoGlobalsOne] at h; exact h.elim
    | block _ b => rw [NoGlobalsOne] at h; rw [reglOne, still_of_noGlobals b h ρ]
    | loop _ b => rw [NoGlobalsOne] at h; rw [reglOne, still_of_noGlobals b h ρ]
    | ifElse a b =>
      rw [NoGlobalsOne] at h
      rw [reglOne, still_of_noGlobals a h.1 ρ, still_of_noGlobals b h.2 ρ]
    | _ => simp [reglOne]
termination_by i => sizeOf i
end

theorem NoGlobals.append {p q : List Instruction} :
    NoGlobals (p ++ q) ↔ NoGlobals p ∧ NoGlobals q := by
  induction p with
  | nil => simp [NoGlobals]
  | cons i is ih =>
    simp only [List.cons_append, NoGlobals, ih, and_assoc]

private theorem falls_single_call (t : CallTarget) :
    Falls [.call t] ∧ ([.call t] : List Instruction) ≠ [] := by
  simp [Falls, flows, flowsOne]

private theorem array_mapM_mem_exists {ε α β : Type} {φ : α → Except ε β}
    {xs : Array α} {ys : Array β} (h : xs.mapM φ = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, φ x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hL : xs.toList.mapM φ with
  | error _ => rw [hL] at h; cases h
  | ok zs =>
    rw [hL] at h; cases h
    have key : ∀ (as : List α) (bs : List β), as.mapM φ = .ok bs →
        ∀ b ∈ bs, ∃ a ∈ as, φ a = .ok b := by
      intro as
      induction as with
      | nil => intro bs hM b hb; cases hM; cases hb
      | cons a as ih =>
        intro bs hM b hb
        rw [List.mapM_cons] at hM
        obtain ⟨y, hy, hM⟩ := bind_ok hM
        obtain ⟨ys, hys, hM⟩ := bind_ok hM
        cases hM
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨a, by simp, hy⟩
        · obtain ⟨x, hx, hEq⟩ := ih ys hys b hb
          exact ⟨x, by simp [hx], hEq⟩
    intro y hy
    obtain ⟨x, hx, hEq⟩ := key xs.toList zs hL y (Array.mem_toList_iff.mpr hy)
    exact ⟨x, Array.mem_toList_iff.mp hx, hEq⟩

end SharedHelpers

/-! ## 1. `.getTag` -/

section GetTagSection

open Fir.Wasm.Emit.ResidentRuntime
open private immediateBody checkedHeapBody alignedHeapBody requireFlag loadFlags heapKindBody
  promotedTagBody equalsConst rewriteRuntimeFunction internalizeOperationWithCallSiteRewrites
  validateInput
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (getTagCallSiteBody getTagCallSiteRewrite
  rewriteRuntimeInstruction internalizeOperationUnchecked validateOutput)
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentCallSite
open Fir.Wasm.Emit.ResidentCallSite (rewriteFunction)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState.function)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState refineFunctionLocalsOnce)

/-- The `.getTag` runtime operation. -/
def IsGetTag (op : RuntimeOp) : Prop := op = .getTag

/-- The exact inline call-site code emitted by `ResidentRuntime.internalizeGetTag`,
calling `fir_getTag` on its cold path. -/
def getTagInlineCode : List Instruction :=
  getTagCallSiteBody.map (rewriteRuntimeInstruction .getTag getTagName)

/-- The code for `.getTag` is `getTagInlineCode`, with cold helper `getTagFunction`. -/
def GetTags : Maker := fun op p f =>
  op = .getTag ∧ f = getTagFunction ∧ p = getTagInlineCode

theorem getTag_helper : isHelper getTagName = true := by decide_names

theorem getTag_free : Free getTagName :=
  Under.free (pre := "fir_getTag") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide_names)

theorem getTag_no_calls : Calls (fun _ => False) getTagFunction.body := by
  unfold getTagFunction
  simp [immediateBody, checkedHeapBody, alignedHeapBody, requireFlag,
    loadFlags, heapKindBody, promotedTagBody, equalsConst,
    Calls, CallsOne]

theorem getTag_settled : Settled getTagFunction :=
  settled_of_silent getTag_free.1 getTag_no_calls

theorem getTag_still : Still getTagFunction.body := by
  refine still_of_noGlobals _ ?_
  unfold getTagFunction
  simp [immediateBody, checkedHeapBody, alignedHeapBody, requireFlag,
    loadFlags, heapKindBody, promotedTagBody, equalsConst,
    NoGlobals, NoGlobalsOne]

theorem getTag_real : getTagFunction.body ≠ [] := by simp [getTagFunction]

theorem getTagInlineCode_calls : Calls (fun n => n = getTagName) getTagInlineCode := by
  unfold getTagInlineCode getTagCallSiteBody
  simp [rewriteRuntimeInstruction, Instruction.mapCalls, Calls, CallsOne]

theorem getTagInlineCode_falls : Falls getTagInlineCode ∧ getTagInlineCode ≠ [] := by
  constructor
  · unfold Falls getTagInlineCode getTagCallSiteBody
    simp [rewriteRuntimeInstruction, Instruction.mapCalls, flows, flowsOne]
  · unfold getTagInlineCode getTagCallSiteBody
    simp

private theorem refineFunctionLocals_loop_fields (r : Array ResidentCallSite.Rewrite) :
    ∀ (fuel : Nat) (st : RefinementState),
      (RefinementState.function (ResidentCallSite.refineFunctionLocals.loop r fuel st)).name =
        (RefinementState.function st).name ∧
      (RefinementState.function (ResidentCallSite.refineFunctionLocals.loop r fuel st)).body =
        (RefinementState.function st).body
  | 0, st => ⟨rfl, rfl⟩
  | fuel + 1, st => by
    unfold ResidentCallSite.refineFunctionLocals.loop
    dsimp only
    have hOnce : (RefinementState.function (refineFunctionLocalsOnce r st)).name =
        (RefinementState.function st).name ∧
        (RefinementState.function (refineFunctionLocalsOnce r st)).body =
        (RefinementState.function st).body := ⟨rfl, rfl⟩
    split
    · exact hOnce
    · have ih := refineFunctionLocals_loop_fields r fuel (refineFunctionLocalsOnce r st)
      exact ⟨ih.1.trans hOnce.1, ih.2.trans hOnce.2⟩

private theorem callSite_rewriteFunction_body {r : Array ResidentCallSite.Rewrite}
    {f g : Function} (ok : rewriteFunction r f = .ok g) :
    g.name = f.name ∧ g.body = rewriteInstructions r f.body := by
  unfold rewriteFunction at ok
  obtain ⟨f2, hRes, hEq⟩ := bind_ok ok
  cases hEq
  have hRef : (ResidentCallSite.refineFunctionLocals r f).name = f.name ∧
      (ResidentCallSite.refineFunctionLocals r f).body = f.body :=
    refineFunctionLocals_loop_fields r _ _
  have hResEq : f2.name = (ResidentCallSite.refineFunctionLocals r f).name ∧
      f2.body = (ResidentCallSite.refineFunctionLocals r f).body := by
    unfold ResidentCallSite.reserveLocals at hRes
    obtain ⟨_, _, hOk⟩ := bind_ok hRes
    cases hOk
    simp
  exact ⟨hResEq.1.trans hRef.1, by rw [hResEq.2, hRef.2]⟩

private theorem callSite_rewriteInstructions_cells {r : Array ResidentCallSite.Rewrite}
    {p : List Instruction} (hBlocks : ∀ i ∈ p, ∃ l b, i = .block l b) :
    rewriteInstructions r p = p.map fun i => (rewriteInstruction r i).headD i := by
  rw [rewriteInstructions]
  induction p with
  | nil => rfl
  | cons i ps ih =>
    obtain ⟨l, b, rfl⟩ := hBlocks i (by simp)
    rw [List.flatMap_cons, List.map_cons, ih fun j mem => hBlocks j (by simp [mem]),
      rewriteInstruction]
    rfl

private theorem getTag_callSite_block (l : FVarId) :
    (rewriteInstruction callSiteRewrites (.block l [.call (.runtime .getTag)])).headD
      (.block l [.call (.runtime .getTag)]) =
    .block l getTagCallSiteBody := by
  rw [rewriteInstruction, rewriteInstructions, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, rewriteInstruction]
  simp [callSiteRewrites, getTagCallSiteRewrite]

theorem getTag_does : Does GetTags .getTag .getTag := by
  intro m out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites at ok
  simp only [validateInput, validateOutput, Bool.false_eq_true, ite_false,
    Bind.bind, Except.bind, pure, Except.pure] at ok
  cases hCS : ResidentCallSite.rewriteModuleFunctions callSiteRewrites m with
  | error e => rw [hCS] at ok; cases ok
  | ok csFns =>
    rw [hCS] at ok
    simp only [Except.mapError] at ok
    have hPost : Post (fun out : Fir.Wasm.Module =>
        getTagFunction ∈ out.functions ∧
        (out.functions = (csFns.map (rewriteRuntimeFunction .getTag getTagName)).push getTagFunction ∨
         out.functions = csFns.map (rewriteRuntimeFunction .getTag getTagName)))
        (internalizeOperationUnchecked .getTag getTagName getTagFunction
          { m with functions := csFns, runtimeOperations := Fir.Wasm.collectRuntimeOps csFns }) := by
      unfold internalizeOperationUnchecked
      post
      all_goals
        first
          | exact ⟨Array.mem_push_self, .inl rfl⟩
          | (rename_i existing hFind hEq
             exact ⟨function_eq_of_beq hEq ▸ Array.mem_of_find?_eq_some hFind, .inr rfl⟩)
    have hOkUnch : internalizeOperationUnchecked .getTag getTagName getTagFunction
        { m with functions := csFns, runtimeOperations := Fir.Wasm.collectRuntimeOps csFns } = .ok out := by
      cases hU : internalizeOperationUnchecked .getTag getTagName getTagFunction
          { m with functions := csFns, runtimeOperations := Fir.Wasm.collectRuntimeOps csFns } with
      | error e => rw [hU] at ok; cases ok
      | ok res => rw [hU] at ok; cases ok; rfl
    obtain ⟨hMemGetTag, hShape⟩ := hPost out hOkUnch
    have hMapM : m.functions.mapM (rewriteFunction callSiteRewrites) = .ok csFns := by
      unfold ResidentCallSite.rewriteModuleFunctions at hCS
      obtain ⟨_, _, hM⟩ := bind_ok hCS
      exact hM
    refine ⟨getTagInlineCode, .inr ⟨getTagFunction, ⟨rfl, rfl, rfl⟩,
      rooted_of_silent hMemGetTag getTag_no_calls getTag_helper getTag_free.1 getTag_real,
      getTagInlineCode_calls⟩, ?_⟩
    intro i f at_ cells
    have hAtCS : ∃ g1, csFns[i]? = some g1 ∧ rewriteFunction callSiteRewrites f = .ok g1 := by
      rw [Array.mapM_eq_mapM_toList] at hMapM
      cases hL : m.functions.toList.mapM (rewriteFunction callSiteRewrites) with
      | error _ => rw [hL] at hMapM; cases hMapM
      | ok ys =>
        rw [hL] at hMapM; cases hMapM
        have key : ∀ (xs ys : List Function), xs.mapM (rewriteFunction callSiteRewrites) = .ok ys →
            ∀ (i : Nat) f, xs[i]? = some f → ∃ g, ys[i]? = some g ∧ rewriteFunction callSiteRewrites f = .ok g := by
          intro xs
          induction xs with
          | nil => intro _ _ i f h; simp at h
          | cons x xs ih =>
            intro ys hM i f hAt
            rw [List.mapM_cons] at hM
            obtain ⟨y, hy, hM⟩ := bind_ok hM
            obtain ⟨zs, hz, hM⟩ := bind_ok hM
            cases hM
            cases i with
            | zero => simp at hAt; subst hAt; exact ⟨y, rfl, hy⟩
            | succ i => exact ih zs hz i f hAt
        obtain ⟨g1, hAt1, hRw1⟩ := key _ _ hL i f (Array.getElem?_toList.trans at_)
        exact ⟨g1, by simpa using hAt1, hRw1⟩
    obtain ⟨g1, hAtG1, hRwG1⟩ := hAtCS
    obtain ⟨_, hBodyG1⟩ := callSite_rewriteFunction_body hRwG1
    have hMapAt : (csFns.map (rewriteRuntimeFunction .getTag getTagName))[i]? =
        some (rewriteRuntimeFunction .getTag getTagName g1) := by
      rw [Array.getElem?_map, hAtG1]; rfl
    have hOutAt : out.functions[i]? = some (rewriteRuntimeFunction .getTag getTagName g1) := by
      rcases hShape with hPush | hSame
      · rw [hPush, Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp hMapAt).1]
        exact congrArg some (Array.getElem?_eq_some_iff.mp hMapAt).2
      · rw [hSame]; exact hMapAt
    refine ⟨rewriteRuntimeFunction .getTag getTagName g1, hOutAt, fun j l block => ?_⟩
    show (g1.body.map (rewriteRuntimeInstruction .getTag getTagName))[j]? =
      some (.block l getTagInlineCode)
    rw [List.getElem?_map, hBodyG1, callSite_rewriteInstructions_cells cells.blocks,
      List.getElem?_map, block]
    simp only [Option.map_some, getTag_callSite_block]
    rw [rewriteRuntimeInstruction, Instruction.mapCalls]
    rfl

theorem getTag_known (s : ResidentLinker.Step) : Known GetTags IsGetTag s := by
  intro plain op hOp
  subst hOp
  by_cases own : s = .getTag
  · rw [own]; exact getTag_does
  · refine .other plain ?_
    cases s <;> first | rfl | exact absurd rfl own

theorem getTag_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved GetTags IsGetTag out c ρ) {op : RuntimeOp} (hOp : IsGetTag op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact getTagInlineCode_falls

end GetTagSection

/-! ## 2. `.isShared` -/

section IsSharedSection

open Fir.Wasm.Emit.ResidentRuntime
open private setShared isSharedHeapBody isSharedAlignedHeapBody requireFlag loadFlags
  sharingHeaderBody refCountSharingBody equalsConst rewriteRuntimeFunction internalizeOperation
  validateInput
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (rewriteRuntimeInstruction internalizeOperationUnchecked
  validateOutput)

/-- The `.isShared` runtime operation. -/
def IsShared (op : RuntimeOp) : Prop := op = .isShared

/-- The code for `.isShared` calls `isSharedFunction`. -/
def IsShareds : Maker := fun op p f =>
  op = .isShared ∧ f = isSharedFunction ∧ p = [.call (.declaration f.name)]

theorem isShared_helper : isHelper isSharedName = true := by decide_names

theorem isShared_free : Free isSharedName :=
  Under.free (pre := "fir_isShared") (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide_names)

theorem isShared_no_calls : Calls (fun _ => False) isSharedFunction.body := by
  unfold isSharedFunction
  simp [setShared, isSharedHeapBody, isSharedAlignedHeapBody, requireFlag,
    loadFlags, sharingHeaderBody, refCountSharingBody, equalsConst,
    Calls, CallsOne]

theorem isShared_settled : Settled isSharedFunction :=
  settled_of_silent isShared_free.1 isShared_no_calls

theorem isShared_still : Still isSharedFunction.body := by
  refine still_of_noGlobals _ ?_
  unfold isSharedFunction
  simp [setShared, isSharedHeapBody, isSharedAlignedHeapBody, requireFlag,
    loadFlags, sharingHeaderBody, refCountSharingBody, equalsConst,
    NoGlobals, NoGlobalsOne]

theorem isShared_real : isSharedFunction.body ≠ [] := by simp [isSharedFunction]

theorem isShared_does : Does IsShareds .isShared .isShared := by
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  have hUnch : Post (fun out => Puts IsShareds .isShared m.functions out.functions)
      (internalizeOperationUnchecked .isShared isSharedName isSharedFunction m) := by
    unfold internalizeOperationUnchecked rewriteRuntimeFunction
    post
    all_goals
      first
        | (refine Puts.map (φ := rewriteRuntimeInstruction .isShared isSharedName)
              (Rewriter.mapCalls _ _) ?_ ((Track.refl _).push _)
           rw [rewriteRuntimeInstruction, Instruction.mapCalls]
           simp only [beq_self_eq_true, ↓reduceIte]
           exact .inr ⟨isSharedFunction, ⟨rfl, rfl, rfl⟩,
             rooted_of_silent Array.mem_push_self isShared_no_calls isShared_helper isShared_free.1 isShared_real,
             by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩⟩)
        | (rename_i existing hFind hEq
           refine Puts.map (φ := rewriteRuntimeInstruction .isShared isSharedName)
              (Rewriter.mapCalls _ _) ?_ (Track.refl _)
           rw [rewriteRuntimeInstruction, Instruction.mapCalls]
           simp only [beq_self_eq_true, ↓reduceIte]
           exact .inr ⟨isSharedFunction, ⟨rfl, rfl, rfl⟩,
             rooted_of_silent (function_eq_of_beq hEq ▸ Array.mem_of_find?_eq_some hFind)
               isShared_no_calls isShared_helper isShared_free.1 isShared_real,
             by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩⟩)
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  simp only [validateInput, validateOutput, Bool.false_eq_true, ite_false,
    Bind.bind, Except.bind, pure, Except.pure]
  intro out hOk
  cases hU : internalizeOperationUnchecked .isShared isSharedName isSharedFunction m with
  | error e => rw [hU] at hOk; cases hOk
  | ok res => rw [hU] at hOk; cases hOk; exact hUnch out hU

theorem isShared_known (s : ResidentLinker.Step) : Known IsShareds IsShared s := by
  intro plain op hOp
  subst hOp
  by_cases own : s = .isShared
  · rw [own]; exact isShared_does
  · refine .other plain ?_
    cases s <;> first | rfl | exact absurd rfl own

theorem isShared_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved IsShareds IsShared out c ρ) {op : RuntimeOp} (hOp : IsShared op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

end IsSharedSection

/-! ## 3. Shared `ResidentFloat.internalizeRuntime` engine -/

section FloatEngine

open private rewriteRuntimeFunction rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat
open Fir.Wasm.Emit.ResidentFloat (runtimeName? runtimeFunction rewriteRuntimeInstruction
  internalizeRuntimeOne internalizeRuntime)

private theorem float_internalizeRuntimeOne_hits {G : Maker} {op : RuntimeOp}
    (hMake : ∀ f, runtimeFunction op = .ok f →
      G op [.call (.declaration f.name)] f ∧
      isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ f.body ≠ [])
    (hNameMatch : ∀ n f, runtimeName? op = some n → runtimeFunction op = .ok f → f.name = n)
    {m out : Fir.Wasm.Module} (ok : internalizeRuntimeOne m op = .ok out) :
    ∃ f, G op [.call (.declaration f.name)] f ∧
      Rooted out.functions f ∧
      Calls (fun n => n = f.name) [.call (.declaration f.name)] ∧
      ∀ (i : Nat) fn, m.functions[i]? = some fn → Cells fn → ∃ g, out.functions[i]? = some g ∧ Cells g ∧
        ∀ (j : Nat) l, fn.body[j]? = some (.block l [.call (.runtime op)]) →
          g.body[j]? = some (.block l [.call (.declaration f.name)]) := by
  have hPost : Post (fun out : Fir.Wasm.Module =>
      ∃ name f, runtimeName? op = some name ∧ runtimeFunction op = .ok f ∧
        out.functions = (m.functions.map (rewriteRuntimeFunction op name)).push f)
      (internalizeRuntimeOne m op) := by
    unfold internalizeRuntimeOne
    post
    exact ⟨_, _, ‹_›, ‹_›, rfl⟩
  obtain ⟨name, f, hName, hFn, hFns⟩ := hPost out ok
  have hFName : f.name = name := hNameMatch name f hName hFn
  obtain ⟨hG, hHelp, hFree, hNo, _, hReal⟩ := hMake f hFn
  have hRw : Rewriter (rewriteRuntimeInstruction op name) := by
    exact Rewriter.mapCalls _ _
  refine ⟨f, hG,
    rooted_of_silent (by rw [hFns]; exact Array.mem_push_self) hNo hHelp hFree.1 hReal,
    by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩, ?_⟩
  intro i fn at_ cells
  have hMapped : Cells { fn with body := fn.body.map (rewriteRuntimeInstruction op name) } :=
    ⟨cells.name, fun x mem => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
      obtain ⟨l, b, rfl⟩ := cells.blocks y hy
      exact ⟨l, _, hRw.block l b⟩⟩
  have hAtMap : (m.functions.map (rewriteRuntimeFunction op name))[i]? =
      some { fn with body := fn.body.map (rewriteRuntimeInstruction op name) } := by
    rw [Array.getElem?_map, at_]; rfl
  refine ⟨_, by
    rw [hFns, Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp hAtMap).1]
    exact congrArg some (Array.getElem?_eq_some_iff.mp hAtMap).2,
    hMapped, fun j l block => ?_⟩
  show (fn.body.map (rewriteRuntimeInstruction op name))[j]? = some (.block l [.call (.declaration f.name)])
  rw [List.getElem?_map, block]
  simp [rewriteRuntimeInstruction, Instruction.mapCalls, hFName]

private theorem float_foldlM_puts {G : Maker} {op : RuntimeOp}
    (hMake : ∀ f, runtimeFunction op = .ok f →
      G op [.call (.declaration f.name)] f ∧
      isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ f.body ≠ [])
    (hNameMatch : ∀ n f, runtimeName? op = some n → runtimeFunction op = .ok f → f.name = n) :
    ∀ (xs : List RuntimeOp) (m out : Fir.Wasm.Module),
      xs.foldlM (init := m) internalizeRuntimeOne = .ok out →
      Puts G op m.functions out.functions
  | [], m, out, ok => by
    cases ok
    exact (Track.refl m.functions).puts
  | x :: xs, m, out, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, hFirst, hRest⟩ := bind_ok ok
    by_cases hEq : x = op
    · subst hEq
      obtain ⟨f, hG, hRoot, hCalls, hBlocks⟩ :=
        float_internalizeRuntimeOne_hits hMake hNameMatch hFirst
      have hRestTr : Track (fun _ => False) mid.functions out.functions := by
        have key : ∀ (ys : List RuntimeOp) (a b : Fir.Wasm.Module),
            ys.foldlM (init := a) internalizeRuntimeOne = .ok b →
            Track (fun _ => False) a.functions b.functions := by
          intro ys
          induction ys with
          | nil => intro a b h; cases h; exact Track.refl _
          | cons y ys ih =>
            intro a b h
            rw [List.foldlM_cons] at h
            obtain ⟨c, hc, hb⟩ := bind_ok h
            exact (float_one a (W := fun _ => False) (fun h => h.elim) c hc).trans (ih c b hb)
        exact key xs mid out hRest
      have hNoOp : Calls (fun n => isHelper n = true) [.call (.declaration f.name)] :=
        hCalls.imp (fun n e => by rw [e]; exact hRoot.helper) _
      refine ⟨[.call (.declaration f.name)],
        .inr ⟨f, hG, hRoot.next hRestTr.stay hRestTr.names, hCalls⟩,
        fun i fn at_ cells => ?_⟩
      obtain ⟨g, atG, cellsG, blkG⟩ := hBlocks i fn at_ cells
      obtain ⟨h, atH, linkGH⟩ := hRestTr i g atG
      exact ⟨h, atH, (linkGH.cells cellsG).cells, fun j l block =>
        (linkGH.cells cellsG).stays j l _ (blkG j l block) hNoOp⟩
    · exact Puts.first (float_one m (W := (· = op)) (by intro h; exact hEq h) mid hFirst)
        (float_foldlM_puts hMake hNameMatch xs mid out hRest)

private theorem float_internalizeRuntime_puts {G : Maker} {op : RuntimeOp}
    (hMake : ∀ f, runtimeFunction op = .ok f →
      G op [.call (.declaration f.name)] f ∧
      isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ f.body ≠ [])
    (hNameMatch : ∀ n f, runtimeName? op = some n → runtimeFunction op = .ok f → f.name = n)
    {m out : Fir.Wasm.Module} (ok : internalizeRuntime m = .ok out) :
    Puts G op m.functions out.functions := by
  unfold internalizeRuntime at ok
  rw [← Array.foldlM_toList] at ok
  exact float_foldlM_puts hMake hNameMatch _ m out ok

private theorem float_strict_does {G : Maker} {op : RuntimeOp}
    (hMake : ∀ f, runtimeFunction op = .ok f →
      G op [.call (.declaration f.name)] f ∧
      isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ f.body ≠ [])
    (hNameMatch : ∀ n f, runtimeName? op = some n → runtimeFunction op = .ok f → f.name = n) :
    Does G op .floatStrict := by
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentFloat.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    exact (float_internalizeRuntime_puts hMake hNameMatch (by assumption)).next
      (Track.append _ (Track.map (floatExternal_rewrites Float_none)))

private theorem float_available_does {G : Maker} {op : RuntimeOp}
    (hMake : ∀ f, runtimeFunction op = .ok f →
      G op [.call (.declaration f.name)] f ∧
      isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ f.body ≠ [])
    (hNameMatch : ∀ n f, runtimeName? op = some n → runtimeFunction op = .ok f → f.name = n) :
    Does G op .floatAvailable := by
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentFloat.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact (Track.refl m.functions).puts
    | exact (float_internalizeRuntime_puts hMake hNameMatch (by assumption)).next
        (Track.append _ (Track.map (floatExternal_rewrites (absent_filter Float_none _))))

end FloatEngine

/-! ## 4. `.objectProj` and `.scalarProj` (runtime + float) -/

section FloatScalarProjFacts

open private requireHeader requireHeapAddress equalsConst from Fir.Wasm.Emit.ResidentFloat

theorem floatScalarProj_under (width off : Nat) :
    Under "fir_sproj_" (ResidentFloat.scalarProjectionName width off) = true := by
  unfold ResidentFloat.scalarProjectionName
  exact under_append "fir_sproj_" s!"f64_{width}_{off}"

theorem floatScalarProj_facts {width off : Nat} {f : Function}
    (h : ResidentFloat.scalarProjectionFunction width off = .ok f) :
    isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  unfold ResidentFloat.scalarProjectionFunction at h
  by_cases hLt : headerBytes + objectSlotBytes * width + off < UInt32.size
  · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst f
    have hU := floatScalarProj_under width off
    have hHelp := Under.helper hU (by decide +kernel) (by decide_names)
    have hFree := Under.free hU (by decide +kernel) (by decide +kernel) (by decide_names)
    refine ⟨hHelp, hFree, ?_, settled_of_silent hFree.1 ?_, ?_, by simp⟩
    · simp [requireHeader, requireHeapAddress, equalsConst, Calls, CallsOne]
    · simp [requireHeader, requireHeapAddress, equalsConst, Calls, CallsOne]
    · apply still_of_noGlobals
      simp [requireHeader, requireHeapAddress, equalsConst, NoGlobals, NoGlobalsOne]
  · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h

end FloatScalarProjFacts

section ProjectionsSection

open Fir.Wasm.Emit.ResidentRuntime
open private projectionHeapBody liveConstructorProjectionBody requireFlag loadFlags equalsConst
  objectProjectionSuffix? scalarProjectionSuffix? wordProjection rewriteRuntimeInstructionBatch
  validateInput
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (objectProjectionFunction usizeProjectionFunction
  scalarProjectionFunction readProjectionFunction internalizeOperationsUnchecked RuntimeBinding
  RuntimeBinding.operation RuntimeBinding.name RuntimeBinding.function validateOutput)

/-- An object-field projection runtime operation. -/
def IsObjectProj (op : RuntimeOp) : Prop := ∃ index result, op = .objectProj index result

/-- A packed scalar-field projection runtime operation. -/
def IsScalarProj (op : RuntimeOp) : Prop := ∃ width off kind, op = .scalarProj width off kind

/-- A USize-field projection runtime operation. -/
def IsUSizeProj (op : RuntimeOp) : Prop := ∃ index, op = .usizeProj index

/-- The code for `.objectProj` calls the helper from `objectProjectionFunction`. -/
def ObjectProjs : Maker := fun op p f =>
  ∃ index result, op = .objectProj index result ∧
    objectProjectionFunction index result = .ok f ∧
    p = [.call (.declaration f.name)]

/-- The code for `.usizeProj` calls the helper from `usizeProjectionFunction`. -/
def USizeProjs : Maker := fun op p f =>
  ∃ index, op = .usizeProj index ∧
    usizeProjectionFunction index = .ok f ∧
    p = [.call (.declaration f.name)]

/-- The code for `.scalarProj` calls either `ResidentRuntime.scalarProjectionFunction`
or (when `kind = .float`) `ResidentFloat.scalarProjectionFunction`. -/
def ScalarProjs : Maker := fun op p f =>
  ∃ width off kind, op = .scalarProj width off kind ∧
    (scalarProjectionFunction width off kind = .ok f ∨
      (kind = .float ∧ ResidentFloat.scalarProjectionFunction width off = .ok f)) ∧
    p = [.call (.declaration f.name)]

theorem objectProj_under {index : Nat} {result : AbiKind} {n : Name}
    (h : readProjectionName? (.objectProj index result) = some n) :
    Under "fir_oproj_" n = true := by
  cases hS : objectProjectionSuffix? result with
  | none => simp [readProjectionName?, hS] at h
  | some s =>
    simp [readProjectionName?, hS] at h
    rw [← h]
    exact under_append "fir_oproj_" s!"{index}_{s}"

theorem usizeProj_under {index : Nat} {n : Name}
    (h : readProjectionName? (.usizeProj index) = some n) :
    Under "fir_uproj_" n = true := by
  have hName : Name.mkSimple s!"fir_uproj_{index}" = n := by
    simpa [readProjectionName?] using h
  rw [← hName]
  exact under_append "fir_uproj_" s!"{index}"

theorem scalarProj_under {width off : Nat} {kind : AbiKind} {n : Name}
    (h : readProjectionName? (.scalarProj width off kind) = some n) :
    Under "fir_sproj_" n = true := by
  cases hS : scalarProjectionSuffix? kind with
  | none => simp [readProjectionName?, hS] at h
  | some s =>
    simp [readProjectionName?, hS] at h
    rw [← h]
    exact under_append "fir_sproj_" s!"{s}_{width}_{off}"

private theorem wordProjection_facts {name : Name} {result : AbiKind}
    {fieldOffset : UInt32} (helper : isHelper name = true) (free : Free name) :
    isHelper (wordProjection name result fieldOffset).name = true ∧
      Free (wordProjection name result fieldOffset).name ∧
      Calls (fun _ => False) (wordProjection name result fieldOffset).body ∧
      Settled (wordProjection name result fieldOffset) ∧
      Still (wordProjection name result fieldOffset).body ∧
      (wordProjection name result fieldOffset).body ≠ [] := by
  refine ⟨helper, free, ?_, settled_of_silent free.1 ?_, ?_, by simp [wordProjection]⟩
  · simp [wordProjection, projectionHeapBody, liveConstructorProjectionBody,
      requireFlag, loadFlags, equalsConst, Calls, CallsOne]
  · simp [wordProjection, projectionHeapBody, liveConstructorProjectionBody,
      requireFlag, loadFlags, equalsConst, Calls, CallsOne]
  · apply still_of_noGlobals
    simp [wordProjection, projectionHeapBody, liveConstructorProjectionBody,
      requireFlag, loadFlags, equalsConst, NoGlobals, NoGlobalsOne]

theorem objectProj_facts {index : Nat} {result : AbiKind} {f : Function}
    (h : objectProjectionFunction index result = .ok f) :
    isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  unfold objectProjectionFunction at h
  cases hN : readProjectionName? (.objectProj index result) with
  | none => rw [hN] at h; cases h
  | some name =>
    rw [hN] at h
    obtain ⟨off, _, hEq⟩ := bind_ok h
    cases hEq
    have hU := objectProj_under hN
    exact wordProjection_facts
      (Under.helper hU (by decide +kernel) (by decide_names))
      (Under.free hU (by decide +kernel) (by decide +kernel) (by decide_names))

theorem usizeProj_facts {index : Nat} {f : Function}
    (h : usizeProjectionFunction index = .ok f) :
    isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  unfold usizeProjectionFunction at h
  cases hN : readProjectionName? (.usizeProj index) with
  | none => rw [hN] at h; cases h
  | some name =>
    rw [hN] at h
    obtain ⟨fieldOffset, _, hEq⟩ := bind_ok h
    cases hEq
    have hU := usizeProj_under hN
    exact wordProjection_facts
      (Under.helper hU (by decide +kernel) (by decide_names))
      (Under.free hU (by decide +kernel) (by decide +kernel) (by decide_names))

theorem scalarProj_facts {width off : Nat} {kind : AbiKind} {f : Function}
    (h : scalarProjectionFunction width off kind = .ok f) :
    isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  unfold scalarProjectionFunction at h
  cases hN : readProjectionName? (.scalarProj width off kind) with
  | none => rw [hN] at h; cases h
  | some name =>
    rw [hN] at h
    obtain ⟨fieldOff, _, hEq⟩ := bind_ok h
    cases hEq
    have hU := scalarProj_under hN
    have hHelp := Under.helper hU (by decide +kernel) (by decide_names)
    have hFree := Under.free hU (by decide +kernel) (by decide +kernel) (by decide_names)
    refine ⟨hHelp, hFree, ?_, settled_of_silent hFree.1 ?_, ?_, by simp⟩
    · simp [projectionHeapBody, liveConstructorProjectionBody,
        requireFlag, loadFlags, equalsConst, Calls, CallsOne, Calls.append]
      cases kind <;> simp [Calls, CallsOne]
    · simp [projectionHeapBody, liveConstructorProjectionBody,
        requireFlag, loadFlags, equalsConst, Calls, CallsOne, Calls.append]
      cases kind <;> simp [Calls, CallsOne]
    · apply still_of_noGlobals
      simp [projectionHeapBody, liveConstructorProjectionBody,
        requireFlag, loadFlags, equalsConst, NoGlobals, NoGlobalsOne, NoGlobals.append]
      cases kind <;> simp [NoGlobals, NoGlobalsOne]

private theorem runtime_batch_forIn_track_mem
    {W : RuntimeOp → Prop}
    (bs : Array RuntimeBinding)
    (fns0 : Array Function) (byName0 : Std.HashMap Name Function) (added0 : Array Function)
    (hInv0 : ∀ k v, byName0.get? k = some v → v ∈ fns0)
    (res : Array Function × Std.HashMap Name Function × Array Function)
    (hLoop : forIn bs (fns0, byName0, added0)
      (fun (binding : RuntimeBinding)
        (__s : Array Function × Std.HashMap Name Function × Array Function) =>
        have functions := __s.1
        have __s := __s.2
        have functionsByName := __s.1
        have addedFunctions := __s.2
        match functionsByName.get? (RuntimeBinding.name binding) with
        | none =>
            have functions := functions.push (RuntimeBinding.function binding)
            have addedFunctions := addedFunctions.push (RuntimeBinding.function binding)
            have functionsByName := functionsByName.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding)
            pure (ForInStep.yield (functions, functionsByName, addedFunctions))
        | some existing =>
            if (existing == RuntimeBinding.function binding) = true then
              pure (ForInStep.yield (functions, functionsByName, addedFunctions))
            else do
              (throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding)) :
                Except ResidentRuntime.LinkError PUnit)
              pure (ForInStep.yield (functions, functionsByName, addedFunctions))) =
      Except.ok res) :
    Track W fns0 res.1 ∧ (∀ b ∈ bs, RuntimeBinding.function b ∈ res.1) := by
  have hTr : Track W fns0 res.1 :=
    Track.forInOf Prod.fst (fun x a r hStep => by
      revert r
      change Post (fun r : ForInStep (Array Function × Std.HashMap Name Function × Array Function) =>
        Track W a.1 r.value.1) _
      post
      all_goals first | exact Track.refl _ | exact (Track.refl _).push _) hLoop
  have hMem : ∀ b ∈ bs, RuntimeBinding.function b ∈ res.1 := by
    rw [← Array.toArray_toList (xs := bs)] at hLoop
    simp only [List.forIn_toArray] at hLoop
    suffices hList : ∀ (xs : List RuntimeBinding) (fns0 : Array Function)
        (byName0 : Std.HashMap Name Function) (added0 : Array Function),
        (∀ k v, byName0.get? k = some v → v ∈ fns0) →
        ∀ (res : Array Function × Std.HashMap Name Function × Array Function),
        forIn xs (fns0, byName0, added0)
          (fun (binding : RuntimeBinding)
            (__s : Array Function × Std.HashMap Name Function × Array Function) =>
            have functions := __s.1
            have __s := __s.2
            have functionsByName := __s.1
            have addedFunctions := __s.2
            match functionsByName.get? (RuntimeBinding.name binding) with
            | none =>
                have functions := functions.push (RuntimeBinding.function binding)
                have addedFunctions := addedFunctions.push (RuntimeBinding.function binding)
                have functionsByName := functionsByName.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding)
                pure (ForInStep.yield (functions, functionsByName, addedFunctions))
            | some existing =>
                if (existing == RuntimeBinding.function binding) = true then
                  pure (ForInStep.yield (functions, functionsByName, addedFunctions))
                else do
                  (throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding)) :
                    Except ResidentRuntime.LinkError PUnit)
                  pure (ForInStep.yield (functions, functionsByName, addedFunctions))) =
          Except.ok res →
        (∀ fn ∈ fns0, fn ∈ res.1) ∧ (∀ b ∈ xs, RuntimeBinding.function b ∈ res.1) by
      intro b hb
      exact (hList bs.toList fns0 byName0 added0 hInv0 res hLoop).2
        b (Array.mem_toList_iff.mpr hb)
    intro xs
    induction xs with
    | nil =>
      intro fns0 byName0 added0 _ res hL
      cases hL; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
    | cons b xs ih =>
      intro fns0 byName0 added0 hInv res hL
      rw [List.forIn_cons] at hL
      dsimp only at hL
      cases hGet : byName0.get? (RuntimeBinding.name b) with
      | none =>
        rw [hGet] at hL
        simp only [pure, Except.pure, Bind.bind, Except.bind] at hL
        have hInv' : ∀ k v,
            (byName0.insert (RuntimeBinding.name b) (RuntimeBinding.function b)).get? k = some v →
            v ∈ fns0.push (RuntimeBinding.function b) := by
          intro k v hk
          simp only [Std.HashMap.get?_eq_getElem?] at hk
          rw [Std.HashMap.getElem?_insert] at hk
          split at hk
          · cases hk; exact Array.mem_push_self
          · exact Array.mem_push_of_mem _ (hInv k v (by simpa [Std.HashMap.get?_eq_getElem?] using hk))
        obtain ⟨hKeep, hRest⟩ := ih _ _ _ hInv' res hL
        refine ⟨fun fn hfn => hKeep fn (Array.mem_push_of_mem _ hfn), fun b' hb' => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hKeep _ Array.mem_push_self
        · exact hRest b' hb'
      | some existing =>
        rw [hGet] at hL
        by_cases hEq : (existing == RuntimeBinding.function b) = true
        · simp only [hEq, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hL
          obtain ⟨hKeep, hRest⟩ := ih _ _ _ hInv res hL
          have hEqF := function_eq_of_beq hEq
          refine ⟨hKeep, fun b' hb' => ?_⟩
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact hKeep _ (hEqF ▸ hInv _ _ hGet)
          · exact hRest b' hb'
        · simp only [hEq, Bind.bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at hL
          cases hL
  exact ⟨hTr, hMem⟩

private theorem functionsByName_init_inv (fns : Array Function) (cap : Nat) :
    ∀ k v, (fns.foldl (init := Std.HashMap.emptyWithCapacity cap)
      (fun byName fn => byName.insert fn.name fn)).get? k = some v → v ∈ fns := by
  have key : ∀ (xs : List Function) (init : Std.HashMap Name Function),
      (∀ k v, init.get? k = some v → v ∈ fns) →
      (∀ x ∈ xs, x ∈ fns) →
      ∀ k v, (xs.foldl (fun byName fn => byName.insert fn.name fn) init).get? k = some v →
        v ∈ fns := by
    intro xs
    induction xs with
    | nil => intro init hInit _ k v hk; exact hInit k v hk
    | cons x xs ih =>
      intro init hInit hSub k v hk
      refine ih (init.insert x.name x) ?_ (fun y hy => hSub y (by simp [hy])) k v hk
      intro k' v' hk'
      simp only [Std.HashMap.get?_eq_getElem?] at hk'
      rw [Std.HashMap.getElem?_insert] at hk'
      split at hk'
      · cases hk'; exact hSub x (by simp)
      · exact hInit k' v' (by simpa [Std.HashMap.get?_eq_getElem?] using hk')
  rw [← Array.foldl_toList]
  exact key fns.toList _ (fun _ _ h => by simp at h) (fun x hx => Array.mem_toList_iff.mp hx)

private theorem readProjectionFunction_name {op : RuntimeOp} {name : Name} {f : Function}
    (hName : readProjectionName? op = some name)
    (hFn : readProjectionFunction op = .ok f) : f.name = name := by
  cases op with
  | objectProj idx res =>
    simp only [readProjectionFunction, RuntimeOp.constructorAccess] at hFn
    unfold objectProjectionFunction at hFn
    rw [hName] at hFn
    obtain ⟨_, _, hEq⟩ := bind_ok hFn; cases hEq; rfl
  | usizeProj idx =>
    simp only [readProjectionFunction, RuntimeOp.constructorAccess] at hFn
    unfold usizeProjectionFunction at hFn
    rw [hName] at hFn
    obtain ⟨_, _, hEq⟩ := bind_ok hFn; cases hEq; rfl
  | scalarProj w off k =>
    simp only [readProjectionFunction, RuntimeOp.constructorAccess] at hFn
    unfold scalarProjectionFunction at hFn
    rw [hName] at hFn
    obtain ⟨_, _, hEq⟩ := bind_ok hFn; cases hEq; rfl
  | _ => simp [readProjectionName?] at hName

private theorem runtime_batch_puts {G : Maker} {op : RuntimeOp}
    (bs : Array RuntimeBinding) (m : Fir.Wasm.Module)
    (hBsSpec : ∀ b ∈ bs, RuntimeBinding.operation b = op →
      (RuntimeBinding.function b).name = RuntimeBinding.name b ∧
      G op [.call (.declaration (RuntimeBinding.function b).name)] (RuntimeBinding.function b) ∧
      isHelper (RuntimeBinding.function b).name = true ∧
      Free (RuntimeBinding.function b).name ∧
      Calls (fun _ => False) (RuntimeBinding.function b).body ∧
      Settled (RuntimeBinding.function b) ∧
      (RuntimeBinding.function b).body ≠ []) :
    Post (fun out => Puts G op m.functions out.functions)
      (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (Track.refl _).puts) (fun _ => ?_)
  post
  all_goals
    obtain ⟨hTr, hMemBs⟩ := runtime_batch_forIn_track_mem (W := (· = op)) bs _ _ #[]
      (functionsByName_init_inv _ _) _ (by assumption)
    refine Puts.map (φ := rewriteRuntimeInstructionBatch _)
      (Rewriter.mapCalls _ _) ?_ hTr
    rw [rewriteRuntimeInstructionBatch, Instruction.mapCalls]
    split
    · next name hGet =>
      obtain ⟨b, hbMem, hbOp, hbName⟩ := entry_of hGet
      obtain ⟨hFName, hG, hHelp, hFree, hNo, _, hReal⟩ := hBsSpec b hbMem hbOp
      refine .inr ⟨RuntimeBinding.function b, by rw [← hbName, ← hFName]; exact hG,
        rooted_of_silent (hMemBs b hbMem) hNo hHelp hFree.1 hReal,
        by rw [Calls, CallsOne, Calls]; exact ⟨by rw [hFName, hbName], trivial⟩⟩
    · exact .inl rfl

private theorem readProjections_does_aux {G : Maker} {op : RuntimeOp}
    (hMake : ∀ f, readProjectionFunction op = .ok f →
      G op [.call (.declaration f.name)] f ∧
      isHelper f.name = true ∧ Free f.name ∧ Calls (fun _ => False) f.body ∧
      Settled f ∧ f.body ≠ []) :
    Does G op .readProjections := by
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentRuntime.internalizeReadProjections
  simp only [validateInput, validateOutput, Bool.false_eq_true, ite_false,
    Bind.bind, Except.bind, pure, Except.pure]
  post
  rename_i _ bs hBs _ result hUnch
  refine runtime_batch_puts bs m (fun b hb hbOp => ?_) result hUnch
  obtain ⟨op', _, hMkB⟩ := array_mapM_mem_exists hBs b hb
  have hSpec : RuntimeBinding.operation b = op' ∧
      readProjectionName? op' = some (RuntimeBinding.name b) ∧
      readProjectionFunction op' = .ok (RuntimeBinding.function b) := by
    cases hN : readProjectionName? op' with
    | none => rw [hN] at hMkB; cases hMkB
    | some n =>
      rw [hN] at hMkB
      obtain ⟨fn, hFn, hEq⟩ := bind_ok hMkB
      cases hEq
      exact ⟨rfl, rfl, hFn⟩
  obtain ⟨hOp'Eq, hProjName, hProjFn⟩ := hSpec
  have hOpEq : op' = op := hOp'Eq.symm.trans hbOp
  subst hOpEq
  have hFName : (RuntimeBinding.function b).name = RuntimeBinding.name b :=
    readProjectionFunction_name hProjName hProjFn
  obtain ⟨hG, hHelp, hFree, hNo, hSet, hReal⟩ := hMake (RuntimeBinding.function b) hProjFn
  exact ⟨hFName, hG, hHelp, hFree, hNo, hSet, hReal⟩

theorem objectProj_does {op : RuntimeOp} (hOp : IsObjectProj op) :
    Does ObjectProjs op .readProjections := by
  obtain ⟨idx, res, rfl⟩ := hOp
  refine readProjections_does_aux fun f hFn => ?_
  have hObjFn : objectProjectionFunction idx res = .ok f := hFn
  obtain ⟨hHelp, hFree, hNo, hSet, _, hReal⟩ := objectProj_facts hObjFn
  exact ⟨⟨idx, res, rfl, hObjFn, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩

theorem objectProj_known (s : ResidentLinker.Step) : Known ObjectProjs IsObjectProj s := by
  intro plain op hOp
  by_cases own : s = .readProjections
  · rw [own]; exact objectProj_does hOp
  · refine .other plain ?_
    obtain ⟨idx, res, rfl⟩ := hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem objectProj_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved ObjectProjs IsObjectProj out c ρ) {op : RuntimeOp} (hOp : IsObjectProj op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

theorem usizeProj_does {op : RuntimeOp} (hOp : IsUSizeProj op) :
    Does USizeProjs op .readProjections := by
  obtain ⟨idx, rfl⟩ := hOp
  refine readProjections_does_aux fun f hFn => ?_
  have hUFn : usizeProjectionFunction idx = .ok f := hFn
  obtain ⟨hHelp, hFree, hNo, hSet, _, hReal⟩ := usizeProj_facts hUFn
  exact ⟨⟨idx, rfl, hUFn, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩

theorem usizeProj_known (s : ResidentLinker.Step) : Known USizeProjs IsUSizeProj s := by
  intro plain op hOp
  by_cases own : s = .readProjections
  · rw [own]; exact usizeProj_does hOp
  · refine .other plain ?_
    obtain ⟨idx, rfl⟩ := hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem usizeProj_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved USizeProjs IsUSizeProj out c ρ) {op : RuntimeOp} (hOp : IsUSizeProj op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

theorem scalarProj_readProjections_does {op : RuntimeOp} (hOp : IsScalarProj op) :
    Does ScalarProjs op .readProjections := by
  obtain ⟨w, off, k, rfl⟩ := hOp
  refine readProjections_does_aux fun f hFn => ?_
  have hScFn : scalarProjectionFunction w off k = .ok f := hFn
  obtain ⟨hHelp, hFree, hNo, hSet, _, hReal⟩ := scalarProj_facts hScFn
  exact ⟨⟨w, off, k, rfl, .inl hScFn, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩

theorem scalarProj_float_strict_does (w off : Nat) :
    Does ScalarProjs (.scalarProj w off .float) .floatStrict := by
  refine float_strict_does (fun f hFn => ?_) (fun n f hN hFn => ?_)
  · have hFlFn : ResidentFloat.scalarProjectionFunction w off = .ok f := hFn
    obtain ⟨hHelp, hFree, hNo, hSet, _, hReal⟩ := floatScalarProj_facts hFlFn
    exact ⟨⟨w, off, .float, rfl, .inr ⟨rfl, hFlFn⟩, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩
  · have hFlFn : ResidentFloat.scalarProjectionFunction w off = .ok f := hFn
    unfold ResidentFloat.scalarProjectionFunction at hFlFn
    by_cases hLt : headerBytes + objectSlotBytes * w + off < UInt32.size
    · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFlFn
      subst f; cases hN; rfl
    · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at hFlFn
      cases hFlFn

theorem scalarProj_float_available_does (w off : Nat) :
    Does ScalarProjs (.scalarProj w off .float) .floatAvailable := by
  refine float_available_does (fun f hFn => ?_) (fun n f hN hFn => ?_)
  · have hFlFn : ResidentFloat.scalarProjectionFunction w off = .ok f := hFn
    obtain ⟨hHelp, hFree, hNo, hSet, _, hReal⟩ := floatScalarProj_facts hFlFn
    exact ⟨⟨w, off, .float, rfl, .inr ⟨rfl, hFlFn⟩, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩
  · have hFlFn : ResidentFloat.scalarProjectionFunction w off = .ok f := hFn
    unfold ResidentFloat.scalarProjectionFunction at hFlFn
    by_cases hLt : headerBytes + objectSlotBytes * w + off < UInt32.size
    · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFlFn
      subst f; cases hN; rfl
    · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at hFlFn
      cases hFlFn

theorem scalarProj_known (s : ResidentLinker.Step) : Known ScalarProjs IsScalarProj s := by
  intro plain op hOp
  obtain ⟨w, off, k, rfl⟩ := hOp
  cases s with
  | readProjections => exact scalarProj_readProjections_does ⟨w, off, k, rfl⟩
  | floatStrict =>
    cases k with
    | float => exact scalarProj_float_strict_does w off
    | _ => exact .other plain rfl
  | floatAvailable =>
    cases k with
    | float => exact scalarProj_float_available_does w off
    | _ => exact .other plain rfl
  | _ => exact .other plain rfl

theorem scalarProj_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved ScalarProjs IsScalarProj out c ρ) {op : RuntimeOp} (hOp : IsScalarProj op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

end ProjectionsSection

/-! ## 5. `.unbox` (all 7 `BoxedScalarKind`s across ScalarBox, Float, String, and ByteArray steps) -/

section UnboxScalarHelpers

open private retypeRaw trapUnless requireHeapAddress requireHeaderWord equalsConst
  returnRetypedUInt8Raw heapUInt32Body heapUInt64Body heapUSizeBody
  from Fir.Wasm.Emit.ResidentScalarBox

private theorem unbox_scalar_no_calls_still_real (kind : BoxedScalarKind)
    (hSc : kind = .uint8 ∨ kind = .uint16 ∨ kind = .uint32 ∨ kind = .uint64 ∨ kind = .usize) :
    Calls (fun _ => False) (emittedFunction kind).body ∧
      Still (emittedFunction kind).body ∧ (emittedFunction kind).body ≠ [] := by
  rcases hSc with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [emittedFunction,
        ResidentScalarBox.unboxUInt8Function, ResidentScalarBox.unboxUInt16Function,
        ResidentScalarBox.unboxUInt32Function, ResidentScalarBox.unboxUInt64Function,
        ResidentScalarBox.unboxUSizeFunction,
        retypeRaw, trapUnless, returnRetypedUInt8Raw,
        heapUInt32Body, heapUInt64Body, heapUSizeBody,
        requireHeapAddress, requireHeaderWord, equalsConst,
        Calls, CallsOne],
      still_of_noGlobals _ (by simp [emittedFunction,
        ResidentScalarBox.unboxUInt8Function, ResidentScalarBox.unboxUInt16Function,
        ResidentScalarBox.unboxUInt32Function, ResidentScalarBox.unboxUInt64Function,
        ResidentScalarBox.unboxUSizeFunction,
        retypeRaw, trapUnless, returnRetypedUInt8Raw,
        heapUInt32Body, heapUInt64Body, heapUSizeBody,
        requireHeapAddress, requireHeaderWord, equalsConst,
        NoGlobals, NoGlobalsOne]),
      by simp [emittedFunction,
        ResidentScalarBox.unboxUInt8Function, ResidentScalarBox.unboxUInt16Function,
        ResidentScalarBox.unboxUInt32Function, ResidentScalarBox.unboxUInt64Function,
        ResidentScalarBox.unboxUSizeFunction,
        requireHeapAddress, trapUnless]⟩

end UnboxScalarHelpers

section UnboxFloatHelpers

open private requireFloatingBoxHeader requireHeader requireHeaderWord
  requireHeapAddress equalsConst
  from Fir.Wasm.Emit.ResidentFloat

private theorem unbox_float_no_calls_still_real (kind : BoxedScalarKind)
    (hFl : kind = .float32 ∨ kind = .float) :
    Calls (fun _ => False) (emittedFunction kind).body ∧
      Still (emittedFunction kind).body ∧ (emittedFunction kind).body ≠ [] := by
  rcases hFl with rfl | rfl <;>
    exact ⟨by simp [emittedFunction,
        ResidentFloat.float32UnboxFunction, ResidentFloat.unboxFunction,
        requireFloatingBoxHeader, requireHeader,
        requireHeaderWord, requireHeapAddress, equalsConst,
        ResidentFloat.float32BoxMarker, ResidentFloat.floatBoxMarker,
        Calls, CallsOne],
      still_of_noGlobals _ (by simp [emittedFunction,
        ResidentFloat.float32UnboxFunction, ResidentFloat.unboxFunction,
        requireFloatingBoxHeader, requireHeader,
        requireHeaderWord, requireHeapAddress, equalsConst,
        ResidentFloat.float32BoxMarker, ResidentFloat.floatBoxMarker,
        NoGlobals, NoGlobalsOne]),
      by simp [emittedFunction,
        ResidentFloat.float32UnboxFunction, ResidentFloat.unboxFunction,
        requireFloatingBoxHeader, requireHeader, requireHeapAddress]⟩

end UnboxFloatHelpers

section UnboxSection

open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (runtimeName? runtimeFunction installBinding Binding
  Binding.operation Binding.name Binding.function)

/-- Any `.unbox` runtime operation. -/
def IsUnbox (op : RuntimeOp) : Prop := ∃ kind, op = .unbox kind

/-- The code for `.unbox` calls `FirTalos.ResidentUnbox.emittedFunction kind`. -/
def Unboxes : Maker := fun op p f =>
  ∃ kind : BoxedScalarKind, op = .unbox kind.abiKind ∧
    f = emittedFunction kind ∧ p = [.call (.declaration f.name)]

theorem unbox_helper (kind : BoxedScalarKind) :
    isHelper (emittedFunction kind).name = true := by
  cases kind <;> decide_names

theorem unbox_free (kind : BoxedScalarKind) :
    Free (emittedFunction kind).name := by
  cases kind with
  | uint8 => exact Under.free (pre := "fir_unbox_uint8") (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  | uint16 => exact Under.free (pre := "fir_unbox_uint16") (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide_names)
  | uint32 => exact Under.free (pre := "fir_unbox_uint32") (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  | uint64 => exact Under.free (pre := "fir_unbox_uint64") (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  | usize => exact Under.free (pre := "fir_unbox_usize") (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  | float32 => exact Under.free (pre := "fir_float32_unbox") (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  | float => exact Under.free (pre := "fir_float_unbox") (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide_names)

theorem unbox_no_calls (kind : BoxedScalarKind) :
    Calls (fun _ => False) (emittedFunction kind).body := by
  cases kind with
  | uint8 => exact (unbox_scalar_no_calls_still_real .uint8 (by simp)).1
  | uint16 => exact (unbox_scalar_no_calls_still_real .uint16 (by simp)).1
  | uint32 => exact (unbox_scalar_no_calls_still_real .uint32 (by simp)).1
  | uint64 => exact (unbox_scalar_no_calls_still_real .uint64 (by simp)).1
  | usize => exact (unbox_scalar_no_calls_still_real .usize (by simp)).1
  | float32 => exact (unbox_float_no_calls_still_real .float32 (by simp)).1
  | float => exact (unbox_float_no_calls_still_real .float (by simp)).1

theorem unbox_settled (kind : BoxedScalarKind) :
    Settled (emittedFunction kind) :=
  settled_of_silent (unbox_free kind).1 (unbox_no_calls kind)

theorem unbox_still (kind : BoxedScalarKind) :
    Still (emittedFunction kind).body := by
  cases kind with
  | uint8 => exact (unbox_scalar_no_calls_still_real .uint8 (by simp)).2.1
  | uint16 => exact (unbox_scalar_no_calls_still_real .uint16 (by simp)).2.1
  | uint32 => exact (unbox_scalar_no_calls_still_real .uint32 (by simp)).2.1
  | uint64 => exact (unbox_scalar_no_calls_still_real .uint64 (by simp)).2.1
  | usize => exact (unbox_scalar_no_calls_still_real .usize (by simp)).2.1
  | float32 => exact (unbox_float_no_calls_still_real .float32 (by simp)).2.1
  | float => exact (unbox_float_no_calls_still_real .float (by simp)).2.1

theorem unbox_real (kind : BoxedScalarKind) :
    (emittedFunction kind).body ≠ [] := by
  cases kind with
  | uint8 => exact (unbox_scalar_no_calls_still_real .uint8 (by simp)).2.2
  | uint16 => exact (unbox_scalar_no_calls_still_real .uint16 (by simp)).2.2
  | uint32 => exact (unbox_scalar_no_calls_still_real .uint32 (by simp)).2.2
  | uint64 => exact (unbox_scalar_no_calls_still_real .uint64 (by simp)).2.2
  | usize => exact (unbox_scalar_no_calls_still_real .usize (by simp)).2.2
  | float32 => exact (unbox_float_no_calls_still_real .float32 (by simp)).2.2
  | float => exact (unbox_float_no_calls_still_real .float (by simp)).2.2

private theorem scalarBox_installBinding_mem {a b : Array Function} {x : Binding}
    (ok : installBinding a x = .ok b) :
    (∀ fn ∈ a, fn ∈ b) ∧ Binding.function x ∈ b := by
  have hPost : Post (fun b => (∀ fn ∈ a, fn ∈ b) ∧ Binding.function x ∈ b) (installBinding a x) := by
    unfold installBinding
    post
    · exact ⟨fun _ h => Array.mem_push_of_mem _ h, Array.mem_push_self⟩
    · rename_i existing hFind hEq
      have hMem := Array.mem_of_find?_eq_some hFind
      have hEqF := function_eq_of_beq hEq
      exact ⟨fun _ h => h, hEqF ▸ hMem⟩
  exact hPost b ok

private theorem scalarBox_foldlM_install_mem (bs : Array Binding)
    (a b : Array Function) (ok : bs.foldlM (init := a) installBinding = .ok b) :
    ∀ x ∈ bs, Binding.function x ∈ b := by
  rw [← Array.foldlM_toList] at ok
  suffices hL : ∀ (xs : List Binding) (a b : Array Function),
      xs.foldlM (init := a) installBinding = .ok b →
      (∀ fn ∈ a, fn ∈ b) ∧ (∀ x ∈ xs, Binding.function x ∈ b) by
    intro x hx
    exact (hL bs.toList a b ok).2 x (Array.mem_toList_iff.mpr hx)
  intro xs
  induction xs with
  | nil => intro a b h; cases h; exact ⟨fun _ h => h, fun _ h => nomatch h⟩
  | cons x xs ih =>
    intro a b h
    rw [List.foldlM_cons] at h
    obtain ⟨c, hc, hb⟩ := bind_ok h
    obtain ⟨hK1, hM1⟩ := scalarBox_installBinding_mem hc
    obtain ⟨hK2, hM2⟩ := ih c b hb
    refine ⟨fun fn hfn => hK2 fn (hK1 fn hfn), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hK2 _ hM1
    · exact hM2 y hy

private theorem scalarBox_unbox_spec (kind : AbiKind) {name : Name} {f : Function}
    (hName : runtimeName? (.unbox kind) = some name)
    (hFn : runtimeFunction (.unbox kind) = .ok f) :
    ∃ bk : BoxedScalarKind, kind = bk.abiKind ∧ f = emittedFunction bk ∧ f.name = name := by
  cases kind <;> simp [runtimeName?] at hName
  all_goals
    subst hName
    simp [runtimeFunction, pure, Except.pure] at hFn
    subst f
  · exact ⟨.uint8, rfl, rfl, rfl⟩
  · exact ⟨.uint16, rfl, rfl, rfl⟩
  · exact ⟨.uint32, rfl, rfl, rfl⟩
  · exact ⟨.uint64, rfl, rfl, rfl⟩
  · exact ⟨.usize, rfl, rfl, rfl⟩

/-- General `Puts` for `ResidentScalarBox.internalizeOperations m ops false` on any
`.unbox kind`. Reused by `.scalarBoxesAvailable`, `.stringOperations`,
`.stringOperationsAvailable`, `.byteArraysAvailable`, and `.byteArraysTrustedAvailable`. -/
private theorem scalarBox_internalizeOperations_puts (kind : AbiKind)
    (m : Fir.Wasm.Module) (ops : Array RuntimeOp) :
    Post (fun out => Puts Unboxes (.unbox kind) m.functions out.functions)
      (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    rename_i bs hBs fns1 hInst _
    have hTrInst : Track (· = .unbox kind) _ fns1 :=
      Track.foldlM (fun _ _ _ => ResidentScalarBox_installs) hInst
    have hMemInst : ∀ b ∈ bs, Binding.function b ∈ fns1 :=
      scalarBox_foldlM_install_mem bs _ fns1 hInst
    refine Puts.map (φ := rewriteInstruction bs) (Rewriter.mapCalls _ _) ?_
      (by first | exact hTrInst | exact hTrInst.push _)
    rw [rewriteInstruction, Instruction.mapCalls]
    cases hFind : bs.find? (fun b => Binding.operation b == .unbox kind) with
    | some b =>
      simp only [Option.map_some]
      have hbMem := Array.mem_of_find?_eq_some hFind
      have hbOp : Binding.operation b = .unbox kind := by
        have hP := Array.find?_some hFind
        exact beq_iff_eq.mp hP
      obtain ⟨op', _, hMk⟩ := array_mapM_mem_exists hBs b hbMem
      have hSpec : Binding.operation b = op' ∧
          runtimeName? op' = some (Binding.name b) ∧
          runtimeFunction op' = .ok (Binding.function b) := by
        cases hN : runtimeName? op' with
        | none => rw [hN] at hMk; cases hMk
        | some n =>
          rw [hN] at hMk
          by_cases hRes : (m.imports.any fun x => x.declaration? == some n) = true
          · simp only [hRes, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw] at hMk
            cases hMk
          · simp only [hRes] at hMk
            obtain ⟨fn, hFn, hEq⟩ := bind_ok hMk; cases hEq; exact ⟨rfl, rfl, hFn⟩
      obtain ⟨hOpEq, hN, hF⟩ := hSpec
      have hSame : op' = .unbox kind := hOpEq.symm.trans hbOp
      subst hSame
      obtain ⟨bk, hBkEq, hFEq, hFName⟩ := scalarBox_unbox_spec kind hN hF
      refine .inr ⟨Binding.function b, ⟨bk, congrArg RuntimeOp.unbox hBkEq, hFEq, by rw [hFName]⟩,
        ?_, by rw [Calls, CallsOne, Calls]; exact ⟨hFName.symm, trivial⟩⟩
      rw [hFEq]
      refine rooted_of_silent ?_ (unbox_no_calls bk) (unbox_helper bk) (unbox_free bk).1 (unbox_real bk)
      rw [← hFEq]
      first | exact hMemInst b hbMem | exact Array.mem_push_of_mem _ (hMemInst b hbMem)
    | none => exact .inl rfl

theorem unbox_scalarBoxes_does (kind : AbiKind) :
    Does Unboxes (.unbox kind) .scalarBoxesAvailable := by
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentScalarBox.internalizeAvailable
  exact scalarBox_internalizeOperations_puts kind m _

end UnboxSection

section UnboxFloatDoes

open Fir.Wasm.Emit.ResidentFloat (runtimeName? runtimeFunction)

private theorem unbox_float_strict_does (bk : BoxedScalarKind)
    (hFl : bk = .float32 ∨ bk = .float) :
    Does Unboxes (.unbox bk.abiKind) .floatStrict := by
  refine float_strict_does (fun f hFn => ?_) (fun n f hN hFn => ?_)
  · rcases hFl with rfl | rfl
    · simp [BoxedScalarKind.abiKind, runtimeFunction, pure, Except.pure] at hFn; subst f
      exact ⟨⟨.float32, rfl, rfl, rfl⟩, unbox_helper .float32, unbox_free .float32,
        unbox_no_calls .float32, unbox_settled .float32, unbox_real .float32⟩
    · simp [BoxedScalarKind.abiKind, runtimeFunction, pure, Except.pure] at hFn; subst f
      exact ⟨⟨.float, rfl, rfl, rfl⟩, unbox_helper .float, unbox_free .float,
        unbox_no_calls .float, unbox_settled .float, unbox_real .float⟩
  · rcases hFl with rfl | rfl <;>
      (simp [BoxedScalarKind.abiKind, runtimeName?] at hN; subst hN;
       simp [BoxedScalarKind.abiKind, runtimeFunction, pure, Except.pure] at hFn; subst f; rfl)

private theorem unbox_float_available_does (bk : BoxedScalarKind)
    (hFl : bk = .float32 ∨ bk = .float) :
    Does Unboxes (.unbox bk.abiKind) .floatAvailable := by
  refine float_available_does (fun f hFn => ?_) (fun n f hN hFn => ?_)
  · rcases hFl with rfl | rfl
    · simp [BoxedScalarKind.abiKind, runtimeFunction, pure, Except.pure] at hFn; subst f
      exact ⟨⟨.float32, rfl, rfl, rfl⟩, unbox_helper .float32, unbox_free .float32,
        unbox_no_calls .float32, unbox_settled .float32, unbox_real .float32⟩
    · simp [BoxedScalarKind.abiKind, runtimeFunction, pure, Except.pure] at hFn; subst f
      exact ⟨⟨.float, rfl, rfl, rfl⟩, unbox_helper .float, unbox_free .float,
        unbox_no_calls .float, unbox_settled .float, unbox_real .float⟩
  · rcases hFl with rfl | rfl <;>
      (simp [BoxedScalarKind.abiKind, runtimeName?] at hN; subst hN;
       simp [BoxedScalarKind.abiKind, runtimeFunction, pure, Except.pure] at hFn; subst f; rfl)

end UnboxFloatDoes

section UnboxStringSection

open Fir.Wasm.Emit.ResidentString (internalizeSelected)

/-- Following `IncrementPlaced.string_puts` verbatim (with the unbox part active
and the increment part skipped via `increments`). -/
private theorem string_unbox32_puts (m : Fir.Wasm.Module) (ds : Array Name)
    (hNone : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Puts Unboxes (.unbox .uint32) m.functions out.functions)
      (internalizeSelected m ds false) := by
  have hInc := fun a => increments (W := (· = .unbox .uint32)) (by rintro _ rfl; rfl) a
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine Puts.next ?_ (Track.append _ (Track.append _ (Track.map (ResidentString_rewrites hNone))))
    first
      | with_reducible exact (Track.refl _).puts
      | exact Puts.first (Post.mapError (hInc _) _ (by assumption))
          (Post.mapError (scalarBox_internalizeOperations_puts .uint32 _ _) _ (by assumption))
      | exact Post.mapError (scalarBox_internalizeOperations_puts .uint32 _ _) _ (by assumption)
      | exact (Post.mapError (hInc _) _ (by assumption)).puts

theorem unbox32_string_does :
    Does Unboxes (.unbox .uint32) .stringOperations ∧
    Does Unboxes (.unbox .uint32) .stringOperationsAvailable := by
  constructor
  · refine Puts.does fun m => ?_
    unfold applyStep
    exact HelperExports.transform_post (string_unbox32_puts m _ String_none)
  · refine Puts.does fun m => ?_
    unfold applyStep
    refine HelperExports.transform_post ?_
    unfold ResidentString.internalizeAvailable
    post
    all_goals first
      | exact string_unbox32_puts m _ (absent_filter String_available_none _)
      | exact (Track.refl _).puts

end UnboxStringSection

section UnboxByteArraySection

open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected)

theorem unbox8_byteArray_does :
    Does Unboxes (.unbox .uint8) .byteArraysAvailable ∧
    Does Unboxes (.unbox .uint8) .byteArraysTrustedAvailable := by
  constructor
  · refine Puts.does fun m => ?_
    unfold applyStep
    refine HelperExports.transform_post ?_
    unfold ResidentByteArray.internalizeAvailable
    post
    all_goals first
      | exact (Track.refl _).puts
      | exact Post.imp (ByteArray_selected (W := (· = .unbox .uint8)) _ _ (absent_filter ByteArray_none _) _)
          fun hTr => hTr.puts
      | exact Post.imp (ByteArray_selected (W := (· = .unbox .uint8)) _ _ (absent_filter ByteArray_none _) _)
          fun hTr => (Post.mapError (scalarBox_internalizeOperations_puts .uint8 m _) _ (by assumption)).next hTr
  · refine Puts.does fun m => ?_
    unfold applyStep
    refine HelperExports.transform_post ?_
    unfold ResidentByteArray.internalizeAvailableTrusted
    post
    all_goals first
      | exact (Track.refl _).puts
      | exact Post.imp (ByteArray_selected (W := (· = .unbox .uint8)) _ _ (absent_filter ByteArray_none _) _)
          fun hTr => hTr.puts
      | exact Post.imp (ByteArray_selected (W := (· = .unbox .uint8)) _ _ (absent_filter ByteArray_none _) _)
          fun hTr => (Post.mapError (scalarBox_internalizeOperations_puts .uint8 m _) _ (by assumption)).next hTr

end UnboxByteArraySection

section UnboxCombined

theorem unbox_known (s : ResidentLinker.Step) : Known Unboxes IsUnbox s := by
  intro plain op hOp
  obtain ⟨kind, rfl⟩ := hOp
  cases s with
  | scalarBoxesAvailable => exact unbox_scalarBoxes_does kind
  | floatStrict =>
    cases kind with
    | float32 => exact unbox_float_strict_does .float32 (.inl rfl)
    | float => exact unbox_float_strict_does .float (.inr rfl)
    | _ => exact .other plain rfl
  | floatAvailable =>
    cases kind with
    | float32 => exact unbox_float_available_does .float32 (.inl rfl)
    | float => exact unbox_float_available_does .float (.inr rfl)
    | _ => exact .other plain rfl
  | stringOperations =>
    cases kind with
    | uint32 => exact unbox32_string_does.1
    | _ => exact .other plain rfl
  | stringOperationsAvailable =>
    cases kind with
    | uint32 => exact unbox32_string_does.2
    | _ => exact .other plain rfl
  | byteArraysAvailable =>
    cases kind with
    | uint8 => exact unbox8_byteArray_does.1
    | _ => exact .other plain rfl
  | byteArraysTrustedAvailable =>
    cases kind with
    | uint8 => exact unbox8_byteArray_does.2
    | _ => exact .other plain rfl
  | _ => exact .other plain rfl

theorem unbox_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved Unboxes IsUnbox out c ρ) {op : RuntimeOp} (hOp : IsUnbox op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

end UnboxCombined

/-! ## 6. `.objectSet`, `.scalarSet`, and `.setTag` -/

section MutationSection

open Fir.Wasm.Emit.ResidentMutation
open private scalarBytes scalarStore rawAddressPrefix requireLiveConstructor equalsConst u32
  checkedOffset rewriteInstruction
  from Fir.Wasm.Emit.ResidentMutation
open Fir.Wasm.Emit.ResidentMutation (objectSetFunction usizeSetFunction scalarSetFunction Binding
  Binding.operation Binding.name Binding.function internalizeBindings)

/-- An object-slot mutation runtime operation. -/
def IsObjectSet (op : RuntimeOp) : Prop := ∃ index field, op = .objectSet index field

/-- A packed-scalar mutation runtime operation. -/
def IsScalarSet (op : RuntimeOp) : Prop := ∃ width off field, op = .scalarSet width off field

/-- A USize-field mutation runtime operation. -/
def IsUSizeSet (op : RuntimeOp) : Prop := ∃ index, op = .usizeSet index

/-- A constructor-tag mutation runtime operation. -/
def IsSetTag (op : RuntimeOp) : Prop := ∃ tag, op = .setTag tag

/-- The code for `.objectSet` calls the helper from `setterFunction`. -/
def ObjectSets : Maker := fun op p f =>
  ∃ ordinal index field, op = .objectSet index field ∧
    setterFunction ordinal (.objectSet index field) = .ok f ∧
    p = [.call (.declaration f.name)]

/-- The code for `.usizeSet` calls the helper from `setterFunction`. -/
def USizeSets : Maker := fun op p f =>
  ∃ ordinal index, op = .usizeSet index ∧
    setterFunction ordinal (.usizeSet index) = .ok f ∧
    p = [.call (.declaration f.name)]

/-- The code for `.scalarSet` calls the helper from `setterFunction`. -/
def ScalarSets : Maker := fun op p f =>
  ∃ ordinal width off field, op = .scalarSet width off field ∧
    setterFunction ordinal (.scalarSet width off field) = .ok f ∧
    p = [.call (.declaration f.name)]

/-- The code for `.setTag` calls the helper from `tagSetterFunction`. -/
def SetTags : Maker := fun op p f =>
  ∃ ordinal tag, op = .setTag tag ∧
    tagSetterFunction ordinal (.setTag tag) = .ok f ∧
    p = [.call (.declaration f.name)]

theorem setter_under (ordinal : Nat) : Under "fir_setter_" (setterName ordinal) = true :=
  under_numbered "fir_setter_" ordinal

theorem tagSetter_under (ordinal : Nat) : Under "fir_set_tag_" (tagSetterName ordinal) = true :=
  under_numbered "fir_set_tag_" ordinal

theorem setter_helper (ordinal : Nat) : isHelper (setterName ordinal) = true :=
  Under.helper (setter_under ordinal) (by decide +kernel) (by decide_names)

theorem setter_free (ordinal : Nat) : Free (setterName ordinal) :=
  Under.free (setter_under ordinal) (by decide +kernel) (by decide +kernel) (by decide_names)

theorem tagSetter_helper (ordinal : Nat) : isHelper (tagSetterName ordinal) = true :=
  Under.helper (tagSetter_under ordinal) (by decide +kernel) (by decide_names)

theorem tagSetter_free (ordinal : Nat) : Free (tagSetterName ordinal) :=
  Under.free (tagSetter_under ordinal) (by decide +kernel) (by decide +kernel) (by decide_names)

theorem objectSet_facts {ordinal index : Nat} {field : AbiKind} {f : Function}
    (h : setterFunction ordinal (.objectSet index field) = .ok f) :
    f.name = setterName ordinal ∧ isHelper f.name = true ∧ Free f.name ∧
      Calls (fun _ => False) f.body ∧ Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  unfold setterFunction at h
  by_cases hWf : (RuntimeOp.objectSet index field).abiWellFormed = true
  · simp only [hWf, RuntimeOp.constructorAccess, ↓reduceIte] at h
    unfold objectSetFunction at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, hEq⟩ := bind_ok h
    cases hEq
    refine ⟨rfl, setter_helper ordinal, setter_free ordinal, ?_,
      settled_of_silent (setter_free ordinal).1 ?_, ?_, by simp [rawAddressPrefix]⟩
    · simp [rawAddressPrefix, requireLiveConstructor, equalsConst, Calls, CallsOne]
    · simp [rawAddressPrefix, requireLiveConstructor, equalsConst, Calls, CallsOne]
    · apply still_of_noGlobals
      simp [rawAddressPrefix, requireLiveConstructor, equalsConst,
        NoGlobals, NoGlobalsOne]
  · simp only [hWf, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h

theorem usizeSet_facts {ordinal index : Nat} {f : Function}
    (h : setterFunction ordinal (.usizeSet index) = .ok f) :
    f.name = setterName ordinal ∧ isHelper f.name = true ∧ Free f.name ∧
      Calls (fun _ => False) f.body ∧ Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  have hU : usizeSetFunction ordinal index = .ok f := by
    simpa [setterFunction, RuntimeOp.abiWellFormed, RuntimeOp.constructorAccess] using h
  unfold usizeSetFunction at hU
  cases hOffset : checkedOffset (ConstructorField.slotOffset index) with
  | error err => rw [hOffset] at hU; cases hU
  | ok fieldOffset =>
    cases hIndex : checkedOffset index with
    | error err => rw [hOffset, hIndex] at hU; cases hU
    | ok indexWord =>
      simp only [hOffset, hIndex, pure, Except.pure, Bind.bind, Except.bind,
        Except.ok.injEq] at hU
      cases hU
      refine ⟨rfl, setter_helper ordinal, setter_free ordinal, ?_,
        settled_of_silent (setter_free ordinal).1 ?_, ?_, by simp [rawAddressPrefix]⟩
      · simp [rawAddressPrefix, requireLiveConstructor, equalsConst, Calls, CallsOne]
      · simp [rawAddressPrefix, requireLiveConstructor, equalsConst, Calls, CallsOne]
      · apply still_of_noGlobals
        simp [rawAddressPrefix, requireLiveConstructor, equalsConst,
          NoGlobals, NoGlobalsOne]

theorem scalarSet_facts {ordinal width off : Nat} {field : AbiKind} {f : Function}
    (h : setterFunction ordinal (.scalarSet width off field) = .ok f) :
    f.name = setterName ordinal ∧ isHelper f.name = true ∧ Free f.name ∧
      Calls (fun _ => False) f.body ∧ Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  unfold setterFunction at h
  by_cases hWf : (RuntimeOp.scalarSet width off field).abiWellFormed = true
  · simp only [hWf, RuntimeOp.constructorAccess, ↓reduceIte] at h
    unfold scalarSetFunction at h
    cases hB : scalarBytes field with
    | none => rw [hB] at h; cases h
    | some bytes =>
      rw [hB] at h
      obtain ⟨fieldOff, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨store, hStore, hEq⟩ := bind_ok h
      cases hEq
      have hStoreFacts : Calls (fun _ => False) store ∧ NoGlobals store := by
        cases field <;> simp [scalarStore, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at hStore
        all_goals subst store; simp [Calls, CallsOne, NoGlobals, NoGlobalsOne]
      refine ⟨rfl, setter_helper ordinal, setter_free ordinal, ?_,
        settled_of_silent (setter_free ordinal).1 ?_, ?_, by simp [rawAddressPrefix]⟩
      · simp [rawAddressPrefix, requireLiveConstructor, equalsConst,
          Calls, CallsOne, hStoreFacts.1]
      · simp [rawAddressPrefix, requireLiveConstructor, equalsConst,
          Calls, CallsOne, hStoreFacts.1]
      · apply still_of_noGlobals
        simp [rawAddressPrefix, requireLiveConstructor, equalsConst,
          NoGlobals, NoGlobalsOne, hStoreFacts.2]
  · simp only [hWf, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h

theorem tagSetter_facts {ordinal tag : Nat} {f : Function}
    (h : tagSetterFunction ordinal (.setTag tag) = .ok f) :
    f.name = tagSetterName ordinal ∧ isHelper f.name = true ∧ Free f.name ∧
      Calls (fun _ => False) f.body ∧ Settled f ∧ Still f.body ∧ f.body ≠ [] := by
  unfold tagSetterFunction at h
  simp only [RuntimeOp.abiWellFormed, ↓reduceIte] at h
  split at h
  · cases h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst f
    refine ⟨rfl, tagSetter_helper ordinal, tagSetter_free ordinal, ?_,
      settled_of_silent (tagSetter_free ordinal).1 ?_, ?_, by simp [rawAddressPrefix]⟩
    · simp [rawAddressPrefix, requireLiveConstructor, equalsConst, Calls, CallsOne]
    · simp [rawAddressPrefix, requireLiveConstructor, equalsConst, Calls, CallsOne]
    · apply still_of_noGlobals
      simp [rawAddressPrefix, requireLiveConstructor, equalsConst,
        NoGlobals, NoGlobalsOne]

private theorem mutation_internalizeBindings_puts {G : Maker} {op : RuntimeOp}
    (bs : Array Binding) (m : Fir.Wasm.Module)
    (hBsSpec : ∀ b ∈ bs, Binding.operation b = op →
      (Binding.function b).name = Binding.name b ∧
      G op [.call (.declaration (Binding.function b).name)] (Binding.function b) ∧
      isHelper (Binding.function b).name = true ∧
      Free (Binding.function b).name ∧
      Calls (fun _ => False) (Binding.function b).body ∧
      Settled (Binding.function b) ∧
      (Binding.function b).body ≠ []) :
    Post (fun out => Puts G op m.functions out.functions) (internalizeBindings bs m) := by
  unfold internalizeBindings
  post
  rename_i fs hLoop
  have hAdded := loop_adds (fun b => Binding.function b) (fun x a => by post; all_goals rfl) hLoop
  subst hAdded
  refine Puts.map (φ := rewriteInstruction _) (Rewriter.mapCalls _ _) ?_ ((Track.refl _).append _)
  rw [rewriteInstruction, Instruction.mapCalls]
  split
  · next name hGet =>
    obtain ⟨b, hbMem, hbOp, hbName⟩ := entry_of hGet
    obtain ⟨hFName, hG, hHelp, hFree, hNo, _, hReal⟩ := hBsSpec b hbMem hbOp
    refine .inr ⟨Binding.function b, by rw [← hbName, ← hFName]; exact hG,
      rooted_of_silent (Array.mem_append_right _ (Array.mem_map.mpr ⟨b, hbMem, rfl⟩))
        hNo hHelp hFree.1 hReal,
      by rw [Calls, CallsOne, Calls]; exact ⟨by rw [hFName, hbName], trivial⟩⟩
  · exact .inl rfl

theorem objectSet_does {op : RuntimeOp} (hOp : IsObjectSet op) :
    Does ObjectSets op .setters := by
  obtain ⟨idx, fld, rfl⟩ := hOp
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i bs hBs result hRes
  refine mutation_internalizeBindings_puts bs m (fun b hb hEqOp => ?_) result hRes
  obtain ⟨⟨op', ord⟩, _, hMk⟩ := array_mapM_mem_exists hBs b hb
  have hSpec : Binding.operation b = op' ∧ Binding.name b = setterName ord ∧
      setterFunction ord op' = .ok (Binding.function b) := by
    dsimp only at hMk
    split at hMk
    · cases hMk
    · obtain ⟨fn, hFn, hEq⟩ := bind_ok hMk; cases hEq; exact ⟨rfl, rfl, hFn⟩
  obtain ⟨hOp'Eq, hNameEq, hFnEq⟩ := hSpec
  have hSameOp : op' = .objectSet idx fld := hOp'Eq.symm.trans hEqOp
  subst hSameOp
  obtain ⟨hFN, hHelp, hFree, hNo, hSet, _, hReal⟩ := objectSet_facts hFnEq
  exact ⟨hFN.trans hNameEq.symm, ⟨ord, idx, fld, rfl, hFnEq, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩

theorem objectSet_known (s : ResidentLinker.Step) : Known ObjectSets IsObjectSet s := by
  intro plain op hOp
  by_cases own : s = .setters
  · rw [own]; exact objectSet_does hOp
  · refine .other plain ?_
    obtain ⟨idx, fld, rfl⟩ := hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem objectSet_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved ObjectSets IsObjectSet out c ρ) {op : RuntimeOp} (hOp : IsObjectSet op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

theorem usizeSet_does {op : RuntimeOp} (hOp : IsUSizeSet op) :
    Does USizeSets op .setters := by
  obtain ⟨idx, rfl⟩ := hOp
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i bs hBs result hRes
  refine mutation_internalizeBindings_puts bs m (fun b hb hEqOp => ?_) result hRes
  obtain ⟨⟨op', ord⟩, _, hMk⟩ := array_mapM_mem_exists hBs b hb
  have hSpec : Binding.operation b = op' ∧ Binding.name b = setterName ord ∧
      setterFunction ord op' = .ok (Binding.function b) := by
    dsimp only at hMk
    split at hMk
    · cases hMk
    · obtain ⟨fn, hFn, hEq⟩ := bind_ok hMk
      cases hEq
      exact ⟨rfl, rfl, hFn⟩
  obtain ⟨hOp'Eq, hNameEq, hFnEq⟩ := hSpec
  have hSameOp : op' = .usizeSet idx := hOp'Eq.symm.trans hEqOp
  subst hSameOp
  obtain ⟨hFN, hHelp, hFree, hNo, hSet, _, hReal⟩ := usizeSet_facts hFnEq
  exact ⟨hFN.trans hNameEq.symm, ⟨ord, idx, rfl, hFnEq, rfl⟩,
    hHelp, hFree, hNo, hSet, hReal⟩

theorem usizeSet_known (s : ResidentLinker.Step) : Known USizeSets IsUSizeSet s := by
  intro plain op hOp
  by_cases own : s = .setters
  · rw [own]; exact usizeSet_does hOp
  · refine .other plain ?_
    obtain ⟨idx, rfl⟩ := hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem usizeSet_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved USizeSets IsUSizeSet out c ρ) {op : RuntimeOp} (hOp : IsUSizeSet op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

theorem scalarSet_does {op : RuntimeOp} (hOp : IsScalarSet op) :
    Does ScalarSets op .setters := by
  obtain ⟨w, off, fld, rfl⟩ := hOp
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i bs hBs result hRes
  refine mutation_internalizeBindings_puts bs m (fun b hb hEqOp => ?_) result hRes
  obtain ⟨⟨op', ord⟩, _, hMk⟩ := array_mapM_mem_exists hBs b hb
  have hSpec : Binding.operation b = op' ∧ Binding.name b = setterName ord ∧
      setterFunction ord op' = .ok (Binding.function b) := by
    dsimp only at hMk
    split at hMk
    · cases hMk
    · obtain ⟨fn, hFn, hEq⟩ := bind_ok hMk; cases hEq; exact ⟨rfl, rfl, hFn⟩
  obtain ⟨hOp'Eq, hNameEq, hFnEq⟩ := hSpec
  have hSameOp : op' = .scalarSet w off fld := hOp'Eq.symm.trans hEqOp
  subst hSameOp
  obtain ⟨hFN, hHelp, hFree, hNo, hSet, _, hReal⟩ := scalarSet_facts hFnEq
  exact ⟨hFN.trans hNameEq.symm, ⟨ord, w, off, fld, rfl, hFnEq, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩

theorem scalarSet_known (s : ResidentLinker.Step) : Known ScalarSets IsScalarSet s := by
  intro plain op hOp
  by_cases own : s = .setters
  · rw [own]; exact scalarSet_does hOp
  · refine .other plain ?_
    obtain ⟨w, off, fld, rfl⟩ := hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem scalarSet_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved ScalarSets IsScalarSet out c ρ) {op : RuntimeOp} (hOp : IsScalarSet op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, _, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

theorem setTag_does {op : RuntimeOp} (hOp : IsSetTag op) :
    Does SetTags op .tagSetters := by
  obtain ⟨tag, rfl⟩ := hOp
  refine Puts.does fun m => ?_
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i bs hBs result hRes
  refine mutation_internalizeBindings_puts bs m (fun b hb hEqOp => ?_) result hRes
  obtain ⟨⟨op', ord⟩, _, hMk⟩ := array_mapM_mem_exists hBs b hb
  have hSpec : Binding.operation b = op' ∧ Binding.name b = tagSetterName ord ∧
      tagSetterFunction ord op' = .ok (Binding.function b) := by
    dsimp only at hMk
    split at hMk
    · cases hMk
    · obtain ⟨fn, hFn, hEq⟩ := bind_ok hMk; cases hEq; exact ⟨rfl, rfl, hFn⟩
  obtain ⟨hOp'Eq, hNameEq, hFnEq⟩ := hSpec
  have hSameOp : op' = .setTag tag := hOp'Eq.symm.trans hEqOp
  subst hSameOp
  obtain ⟨hFN, hHelp, hFree, hNo, hSet, _, hReal⟩ := tagSetter_facts hFnEq
  exact ⟨hFN.trans hNameEq.symm, ⟨ord, tag, rfl, hFnEq, rfl⟩, hHelp, hFree, hNo, hSet, hReal⟩

theorem setTag_known (s : ResidentLinker.Step) : Known SetTags IsSetTag s := by
  intro plain op hOp
  by_cases own : s = .tagSetters
  · rw [own]; exact setTag_does hOp
  · refine .other plain ?_
    obtain ⟨tag, rfl⟩ := hOp
    cases s <;> first | rfl | exact absurd rfl own

theorem setTag_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved SetTags IsSetTag out c ρ) {op : RuntimeOp} (hOp : IsSetTag op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

end MutationSection

/-! ## 7. `.delete` (in `.releases`, alongside `DecrementPlaced`) -/

section DeleteSection

open Fir.Wasm.Emit.ResidentRelease
open private deleteAlignedBody deleteLiveBody deleteReleasedBody rewriteInstruction
  from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (deleteWrapper operationFunction rewriteFunction
  specializeCheckedDecrementInstructions)

/-- The `.delete` runtime operation. -/
def IsDelete (op : RuntimeOp) : Prop := op = .delete

/-- The code for `.delete` calls `deleteWrapper ordinal recycle`. -/
def Deletes : Maker := fun op p f =>
  ∃ ordinal recycle, op = .delete ∧
    f = deleteWrapper ordinal recycle ∧
    p = [.call (.declaration f.name)]

theorem delete_calls (ordinal : Nat) (recycle : Bool) :
    Calls (fun n => n = releaseHeaderName ∨ (recycle = true ∧ n = ResidentAllocator.recycleName))
      (deleteWrapper ordinal recycle).body := by
  cases recycle <;>
    simp [deleteWrapper, deleteAlignedBody, deleteLiveBody, deleteReleasedBody,
      finishReleaseBody, equalsConst, Calls, CallsOne]

private theorem toDigitsCore_ne_h (fuel n : Nat) (ds : List Char)
    (hDs : ∀ c ∈ ds, c ≠ 'h') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, c ≠ 'h' := by
  induction fuel generalizing n ds with
  | zero => rw [Fir.LeanIR.CoreBodies.nat_toDigitsCore_zero]; exact hDs
  | succ f ih =>
    rw [Fir.LeanIR.CoreBodies.nat_toDigitsCore_succ]
    have hDig : Nat.digitChar (n % 10) ≠ 'h' := by
      have hLt : n % 10 < 10 := Nat.mod_lt n (by omega)
      have : ∀ k < 10, Nat.digitChar k ≠ 'h' := by
        intro k small same
        have code := Nat.toNat_digitChar_of_lt_ten small
        rw [same] at code
        have : 'h'.toNat = 104 := by decide
        omega
      exact this _ hLt
    split
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · exact hDig
      · exact hDs c hc
    · exact ih (n / 10) (Nat.digitChar (n % 10) :: ds) (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hDig
        · exact hDs c hc)

private theorem releaseHeader_ne_releaseName (ordinal : Nat) :
    releaseHeaderName ≠ releaseName ordinal := by
  intro h
  unfold releaseHeaderName releaseName Name.mkSimple at h
  have hStr : ("fir_release_header" : String) = "fir_release_" ++ toString ordinal := by
    injection h
  have hChars : ("header" : String).toList = (toString ordinal).toList := by
    have := congrArg (fun s : String => s.toList.drop 12) hStr
    simpa [String.toList_append] using this
  have hIn : 'h' ∈ (toString ordinal).toList := by
    rw [← hChars]; simp
  have hDig : ∀ c ∈ Nat.toDigits 10 ordinal, c ≠ 'h' := by
    rw [Fir.LeanIR.CoreBodies.nat_toDigits_eq]
    exact toDigitsCore_ne_h (ordinal + 1) ordinal [] (fun _ h => nomatch h)
  exact hDig 'h' (by simpa [toString, Nat.toList_repr] using hIn) rfl

theorem delete_settled (ordinal : Nat) (recycle : Bool) :
    Settled (deleteWrapper ordinal recycle) where
  name := (release_free ordinal).1
  calls := (delete_calls ordinal recycle).imp (fun n h => by
    rcases h with rfl | ⟨_, rfl⟩ <;> decide_names) _
  tail := by
    cases recycle with
    | false =>
      have hNeRel : releaseHeaderName ≠ releaseName ordinal := releaseHeader_ne_releaseName ordinal
      simp [deleteWrapper, deleteAlignedBody, deleteLiveBody, deleteReleasedBody,
        finishReleaseBody, equalsConst,
        containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, hNeRel]
    | true =>
      have hNeRec : ResidentAllocator.recycleName ≠ releaseName ordinal := by
        intro e
        have hW := release_wrapper ordinal
        rw [← e] at hW; revert hW; decide +kernel
      simp [deleteWrapper, deleteAlignedBody, deleteLiveBody, deleteReleasedBody,
        finishReleaseBody, equalsConst,
        containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, hNeRec]

theorem delete_still (ordinal : Nat) (recycle : Bool) :
    Still (deleteWrapper ordinal recycle).body := by
  refine still_of_noGlobals _ ?_
  cases recycle <;>
    simp [deleteWrapper, deleteAlignedBody, deleteLiveBody, deleteReleasedBody,
      finishReleaseBody, equalsConst, NoGlobals, NoGlobalsOne]

theorem delete_real (ordinal : Nat) (recycle : Bool) :
    (deleteWrapper ordinal recycle).body ≠ [] := by
  simp [deleteWrapper]

/-- Refinement of `DecrementPlaced.releases_form` also recording that
`recycle = true` implies `ResidentAllocator.recycleName` is already defined in `m.functions`. -/
theorem releases_form_recycle {m out : Fir.Wasm.Module}
    (ok : internalizeReleases m false = .ok out) :
    ∃ (ops : Array RuntimeOp) (df : Function) (recycle : Bool) (ws : List Function),
      (recycle = true → ∃ g ∈ m.functions, g.name = ResidentAllocator.recycleName) ∧
      decrementOnceFunction m.closureDescriptors recycle = .ok df ∧
      ops.toList.zipIdx.mapM (fun x => operationFunction x.2 x.1 recycle) = .ok ws ∧
      out.functions = (specializeCheckedDecrements m).functions.map
        (rewriteFunction (ops.toList.zipIdx.map fun x => (x.1, releaseName x.2))) ++
        #[releaseHeaderFunction, df] ++ ws.toArray := by
  revert out
  change Post (fun out : Fir.Wasm.Module => _) _
  unfold internalizeReleases
  simp only [Bool.false_eq_true, ite_false]
  post
  refine ⟨_, _, _, _, fun hRec => ?_, ‹_›, ‹_›, rfl⟩
  rw [Array.any_iff_exists] at hRec
  obtain ⟨i, hi, hEq⟩ := hRec
  have hAt : (specializeCheckedDecrements m).functions[i] =
      specializeCheckedDecrementFunction (m.functions[i]'(by simpa [specializeCheckedDecrements] using hi)) := by
    simp [specializeCheckedDecrements]
  rw [hAt] at hEq
  exact ⟨m.functions[i]'(by simpa [specializeCheckedDecrements] using hi),
    Array.getElem_mem _, beq_iff_eq.mp hEq.2.2⟩

theorem delete_does : Does Deletes .delete .releases := by
  intro m out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  obtain ⟨ops, df, recycle, ws, hRecIn, _, wrappers, form⟩ := releases_form_recycle ok
  generalize rs : (ops.toList.zipIdx.map fun x => (x.1, releaseName x.2)) = table at form
  refine ⟨[rewriteInstruction table (.call (.runtime .delete))], ?_, fun i f at_ cells => ?_⟩
  · rw [rewriteInstruction, Instruction.mapCalls_table]
    split
    · next op' name found =>
      refine .inr ?_
      have same := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      rw [← rs] at mem
      obtain ⟨⟨op, k⟩, inside, eq⟩ := List.mem_map.mp mem
      cases eq
      cases beq_iff_eq.mp same
      obtain ⟨f, there, made⟩ := list_mapM_image wrappers _ inside
      simp only [operationFunction, pure, Except.pure, Except.ok.injEq] at made
      subst f
      have hCallsIn : Calls (fun n => ∃ g ∈ out.functions, g.name = n)
          (deleteWrapper k recycle).body := by
        refine (delete_calls k recycle).imp (fun n hn => ?_) _
        rcases hn with rfl | ⟨hRec, rfl⟩
        · exact ⟨releaseHeaderFunction, by
            rw [form]; exact Array.mem_append_left _ (Array.mem_append_right _ (by simp)), rfl⟩
        · obtain ⟨g0, hMem0, hName0⟩ := hRecIn hRec
          refine ⟨rewriteFunction table (specializeCheckedDecrementFunction g0), ?_, hName0⟩
          rw [form]
          refine Array.mem_append_left _ (Array.mem_append_left _ ?_)
          exact Array.mem_map_of_mem (Array.mem_map_of_mem hMem0)
      refine ⟨deleteWrapper k recycle, ⟨k, recycle, rfl, rfl, rfl⟩,
        ⟨⟨deleteWrapper k recycle, by rw [form]; exact Array.mem_append_right _ (by simpa using there),
          .refl _⟩,
         delete_settled k recycle, hCallsIn, release_helper k, delete_real k recycle⟩,
        by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩⟩
    · exact .inl rfl
  · refine ⟨rewriteFunction table (specializeCheckedDecrementFunction f), ?_, fun j l block => ?_⟩
    · have here : ((specializeCheckedDecrements m).functions.map (rewriteFunction table))[i]? =
          some (rewriteFunction table (specializeCheckedDecrementFunction f)) := by
        simp [specializeCheckedDecrements, at_]
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp here
      rw [form, Array.append_assoc, Array.getElem?_append_left lt]; exact here
    · show (List.map (rewriteInstruction table) (specializeCheckedDecrementInstructions _ f.body))[j]? = _
      rw [specialize_blocks _ _ cells.blocks, List.getElem?_map, List.getElem?_map, block]
      simp only [Option.map_some]
      rw [specializeCheckedDecrementInstructions, specializeCheckedDecrementInstructions]
      · have one : ∀ b, rewriteInstruction table (.block l b) = .block l (b.map (rewriteInstruction table)) := by
          intro b; rw [rewriteInstruction, Instruction.mapCalls]
        exact congrArg some (one _)
      all_goals simp

theorem delete_known (s : ResidentLinker.Step) : Known Deletes IsDelete s := by
  intro plain op hOp
  subst hOp
  by_cases own : s = .releases
  · rw [own]; exact delete_does
  · refine .other plain ?_
    cases s <;> first | rfl | exact absurd rfl own

theorem delete_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved Deletes IsDelete out c ρ) {op : RuntimeOp} (hOp : IsDelete op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, ⟨_, _, _, _, call⟩, _⟩
  · rw [same]; exact falls_single_call _
  · rw [call]; exact falls_single_call _

end DeleteSection

/-! ## 8. Combined 13-op non-allocating `Known` + `link_nonAllocating` + `link_readWriteDelete` -/

section Combined

open private decrementOnceCall checkedDecrementCalls from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (decrementWrapper)
open private incrementBody persistentBody liveHeapBody alignedHeapBody equalsConst
  from Fir.Wasm.Emit.ResidentReferenceCount
open Fir.Wasm.Emit.ResidentReferenceCount (checkedImmediateBody heapBody)

theorem decrement_still {ordinal : Nat} {check : Bool} {f : Function}
    (made : decrementWrapper ordinal 1 check = .ok f) : Still f.body := by
  refine still_of_noGlobals _ ?_
  cases check <;> cases made <;>
    simp [decrementOnceCall, checkedDecrementCalls, NoGlobals, NoGlobalsOne]

theorem increment_still_body {ordinal amount : Nat} {check : Bool} {f : Function}
    (made : ResidentReferenceCount.incrementFunction ordinal amount check = .ok f) :
    Still f.body := by
  refine still_of_noGlobals _ ?_
  cases made
  cases check <;>
    simp [checkedImmediateBody, heapBody, alignedHeapBody, liveHeapBody, persistentBody,
      incrementBody, equalsConst, NoGlobals, NoGlobalsOne] <;>
    (by_cases small : amount ≤ 2147483647 <;> simp [small, NoGlobals, NoGlobalsOne])

/-- All 9 read / setter / tag-setter / unbox / delete core operations. -/
def ReadWriteDelete9Ops (op : RuntimeOp) : Prop :=
  IsGetTag op ∨ IsShared op ∨ IsObjectProj op ∨ IsScalarProj op ∨ IsUnbox op ∨
    IsObjectSet op ∨ IsScalarSet op ∨ IsSetTag op ∨ IsDelete op

/-- Combined `Maker` for all 9 read / setter / tag-setter / unbox / delete core operations. -/
def ReadWriteDelete9Maker : Maker :=
  GetTags.or (IsShareds.or (ObjectProjs.or (ScalarProjs.or (Unboxes.or
    (ObjectSets.or (ScalarSets.or (SetTags.or Deletes)))))))

/-- Every linker step is known for all 9 read / setter / tag-setter / unbox / delete operations. -/
theorem readWriteDelete9_known (s : ResidentLinker.Step) :
    Known ReadWriteDelete9Maker ReadWriteDelete9Ops s :=
  (getTag_known s).or ((isShared_known s).or ((objectProj_known s).or
    ((scalarProj_known s).or ((unbox_known s).or ((objectSet_known s).or
      ((scalarSet_known s).or ((setTag_known s).or (delete_known s))))))))

/-- All **13** non-allocating core operations: the 9 read/setter/tagSetter/unbox/delete
ops, `.inc`, `.dec 1`, and the two USize-field operations. -/
def NonAllocatingOps (op : RuntimeOp) : Prop :=
  ReadWriteDelete9Ops op ∨ IsIncrement op ∨ IsDecrement op ∨ IsUSizeProj op ∨ IsUSizeSet op

/-- Combined `Maker` for all **13** non-allocating core operations, built via `Maker.or`. -/
def NonAllocatingMaker : Maker :=
  ReadWriteDelete9Maker.or (Increments.or (Decrements.or (USizeProjs.or USizeSets)))

/-- Every linker step is known for all **13** non-allocating core operations (via `Known.or`). -/
theorem nonAllocating_known (s : ResidentLinker.Step) :
    Known NonAllocatingMaker NonAllocatingOps s :=
  (readWriteDelete9_known s).or ((increments_known s).or
    ((decrements_known s).or ((usizeProj_known s).or (usizeSet_known s))))

theorem nonAllocating_not_cacheSet :
    ∀ op, NonAllocatingOps op → ResidentCache.isCacheSet op = false := by
  rintro op ((rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | rfl) | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl

theorem nonAllocating_free :
    ∀ op p f, NonAllocatingOps op → NonAllocatingMaker op p f → Free f.name := by
  intro op p f _ hM
  rcases hM with (⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, hFn, _⟩ | ⟨_, _, _, _, hFn, _⟩ |
      ⟨k, _, rfl, _⟩ | ⟨_, _, _, _, hFn, _⟩ | ⟨_, _, _, _, _, hFn, _⟩ |
      ⟨_, _, _, hFn, _⟩ | ⟨ord, _, _, rfl, _⟩) |
    ⟨_, _, _, _, hFn, _⟩ | ⟨ord, _, _, _, hFn, _⟩ |
    ⟨_, _, hFn, _⟩ | ⟨_, _, _, hFn, _⟩
  · exact getTag_free
  · exact isShared_free
  · exact (objectProj_facts hFn).2.1
  · rcases hFn with hSc | ⟨_, hFl⟩
    · exact (scalarProj_facts hSc).2.1
    · exact (floatScalarProj_facts hFl).2.1
  · exact unbox_free k
  · exact (objectSet_facts hFn).2.2.1
  · exact (scalarSet_facts hFn).2.2.1
  · exact (tagSetter_facts hFn).2.2.1
  · exact release_free ord
  · exact increment_free hFn
  · rw [wrapper_name hFn]; exact release_free ord
  · exact (usizeProj_facts hFn).2.1
  · exact (usizeSet_facts hFn).2.2.1

/-- Every helper emitted for any of the 13 non-allocating core operations uses no globals
(`Still f.body`), so `Moved ρ f g` immediately yields `Same f g`. -/
theorem nonAllocating_still {op : RuntimeOp} {p : List Instruction} {f : Function}
    (hM : NonAllocatingMaker op p f) : Still f.body := by
  rcases hM with (⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, hFn, _⟩ | ⟨_, _, _, _, hFn, _⟩ |
      ⟨k, _, rfl, _⟩ | ⟨_, _, _, _, hFn, _⟩ | ⟨_, _, _, _, _, hFn, _⟩ |
      ⟨_, _, _, hFn, _⟩ | ⟨ord, rec, _, rfl, _⟩) |
    ⟨_, _, _, _, hFn, _⟩ | ⟨_, _, _, _, hFn, _⟩ |
    ⟨_, _, hFn, _⟩ | ⟨_, _, _, hFn, _⟩
  · exact getTag_still
  · exact isShared_still
  · exact (objectProj_facts hFn).2.2.2.2.1
  · rcases hFn with hSc | ⟨_, hFl⟩
    · exact (scalarProj_facts hSc).2.2.2.2.1
    · exact (floatScalarProj_facts hFl).2.2.2.2.1
  · exact unbox_still k
  · exact (objectSet_facts hFn).2.2.2.2.2.1
  · exact (scalarSet_facts hFn).2.2.2.2.2.1
  · exact (tagSetter_facts hFn).2.2.2.2.2.1
  · exact delete_still ord rec
  · exact increment_still_body hFn
  · exact decrement_still hFn
  · exact (usizeProj_facts hFn).2.2.2.2.1
  · exact (usizeSet_facts hFn).2.2.2.2.2.1

/-- `link_shape` with exact call-site code and helper presence for all **13**
non-allocating core runtime operations, sharing ONE `(c, ρ)`. -/
theorem link_nonAllocating
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (planned : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
      Resolved NonAllocatingMaker NonAllocatingOps out c ρ :=
  link_code (.none nonAllocating_not_cacheSet) nonAllocating_free planned
    (fun s _ _ => nonAllocating_known s) ok

/-- `Layout.falls` for all **13** non-allocating core operations. -/
theorem nonAllocating_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved NonAllocatingMaker NonAllocatingOps out c ρ)
    {op : RuntimeOp} (hOp : NonAllocatingOps op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, hM, _⟩
  · rw [same]; exact falls_single_call _
  · rcases hM with (⟨_, _, call⟩ | ⟨_, _, call⟩ | ⟨_, _, _, _, call⟩ | ⟨_, _, _, _, _, call⟩ |
        ⟨_, _, _, call⟩ | ⟨_, _, _, _, _, call⟩ | ⟨_, _, _, _, _, _, call⟩ |
        ⟨_, _, _, _, call⟩ | ⟨_, _, _, _, call⟩) |
      ⟨_, _, _, _, _, call⟩ | ⟨_, _, _, _, _, call⟩ | ⟨_, _, _, call⟩ |
      ⟨_, _, _, _, call⟩
    · rw [call]; exact getTagInlineCode_falls
    all_goals rw [call]; exact falls_single_call _

/-- Backward-compatible alias: 10-op `ReadWriteDelete` (all 9 read/setter/tagSetter/unbox/delete
ops + `DecrementPlaced.Decrements`), also picked cleanly from `link_nonAllocating`. -/
abbrev ReadWriteDeleteOps (op : RuntimeOp) : Prop :=
  ReadWriteDelete9Ops op ∨ IsDecrement op

abbrev ReadWriteDeleteMaker : Maker :=
  ReadWriteDelete9Maker.or Decrements

theorem readWriteDelete_known (s : ResidentLinker.Step) :
    Known ReadWriteDeleteMaker ReadWriteDeleteOps s :=
  (readWriteDelete9_known s).or (decrements_known s)

private theorem notReadWriteDeleteUSizeProj (index : Nat) :
    ¬ ReadWriteDeleteOps (.usizeProj index) := by
  simp [ReadWriteDeleteOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
    IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsDecrement]

private theorem notReadWriteDeleteUSizeSet (index : Nat) :
    ¬ ReadWriteDeleteOps (.usizeSet index) := by
  simp [ReadWriteDeleteOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
    IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsDecrement]

theorem link_readWriteDelete
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (planned : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
      Resolved ReadWriteDeleteMaker ReadWriteDeleteOps out c ρ := by
  obtain ⟨p, s, first, front, c, ρ, shape, all⟩ := link_nonAllocating planned ok
  refine ⟨p, s, first, front, c, ρ, shape,
    all.pick (fun op h => by
      rcases h with h9 | hDec
      · exact .inl h9
      · exact .inr (.inr (.inl hDec))) ?_⟩
  intro op p' f hOp hM
  rcases hM with h9 | hRest
  · exact .inl h9
  · rcases hRest with hInc | hRest
    · rcases hInc with ⟨_, _, _, eq, _⟩
      rcases hOp with (rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> cases eq
    · rcases hRest with hDec | hRest
      · exact .inr hDec
      · rcases hRest with hUProj | hUSet
        · rcases hUProj with ⟨idx, hEq, _, _⟩
          cases hEq
          exact False.elim (notReadWriteDeleteUSizeProj idx hOp)
        · rcases hUSet with ⟨_, idx, hEq, _, _⟩
          have hOp' : ReadWriteDeleteOps (.usizeSet idx) := by simpa [hEq] using hOp
          exact False.elim (notReadWriteDeleteUSizeSet idx hOp')

end Combined

end FirTalos.Binary.HelperStays
