module

public import FirTalos.Binary.HelperExports
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.HostedAdapterCoverage
import all Fir.Wasm.Emit.BinaryNames
import all Fir.Wasm.Emit.ResidentAllocator
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentCache
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentConstructor
import all Fir.Wasm.Emit.ResidentFallback
import all Fir.Wasm.Emit.ResidentFixedWidth
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentHash
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.ResidentLiteral
import all Fir.Wasm.Emit.ResidentMutation
import all Fir.Wasm.Emit.ResidentName
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentNatMod
import all Fir.Wasm.Emit.ResidentNatShift
import all Fir.Wasm.Emit.ResidentNumeric
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentPlatform
import all Fir.Wasm.Emit.ResidentReferenceCount
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentString
import all Fir.Wasm.Emit.ResidentUSize
import all Fir.Wasm.Emit.ResidentDeadCode

/-!
# The closure tables of the binary

A closure stores the number of its target and the number of its capture list.
These numbers are places in two tables of the module. `compiled` says that the
linked module has the tables of the lowered program, in the same order. Only the
names of the targets change, by the renaming of `BinaryNames.prepare`.

The proof goes through every step of the linker, for any policy that checks the
module once. It says nothing about the code that reads the tables.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

namespace FirTalos.Binary.ClosureTables

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open HelperExports (Post Post.bind Post.ok Post.pure Post.throw Post.error Post.mapError Post.loopAt Post.pureBind Post.throwBind Post.keep Post.ite)
open Fir.Wasm.Emit.ResidentLinker (applyStep transform)

/-- The numbers of closure targets and of capture lists. -/
abbrev tables (m : Fir.Wasm.Module) : Array Name × Array (Array AbiKind) := (m.closureDispatch, m.closureDescriptors)

/-- A step that leaves the closure tables alone. -/
abbrev Keeps {ε : Type} (link : Fir.Wasm.Module → Except ε Fir.Wasm.Module) : Prop :=
  ∀ m, Post (fun out => tables out = tables m) (link m)

/-- Run through a `do` block to each value that it returns. -/
macro "post" : tactic => `(tactic| repeat' with_reducible first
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

macro "installer" : tactic => `(tactic| (
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first | rfl | assumption | (split <;> rfl)))

theorem allocator_install : Keeps (ResidentAllocator.install · false) := by
  intro m
  unfold ResidentAllocator.install
  installer

theorem bigNumeric : Keeps (ResidentBigNumeric.internalize · false) := by
  intro m
  unfold ResidentBigNumeric.internalize
  installer

theorem constructors : Keeps (ResidentConstructor.internalizeConstructors · false) := by
  intro m
  unfold ResidentConstructor.internalizeConstructors
  installer

theorem natArithmetic : Keeps (ResidentNatArithmetic.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatArithmetic.internalizeAvailable
  installer

theorem natMod : Keeps (ResidentNatMod.internalize · false) := by
  intro m
  unfold ResidentNatMod.internalize
  installer

theorem natShift : Keeps (ResidentNatShift.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatShift.internalizeAvailable
  installer

theorem numeric : Keeps (ResidentNumeric.internalize · false) := by
  intro m
  unfold ResidentNumeric.internalize
  installer

theorem numeric_available : Keeps (ResidentNumeric.internalizeAvailable · false) := by
  intro m
  unfold ResidentNumeric.internalizeAvailable
  installer

theorem increments : Keeps (ResidentReferenceCount.internalizeIncrements · false) := by
  intro m
  unfold ResidentReferenceCount.internalizeIncrements
  installer

theorem usize : Keeps (ResidentUSize.internalizeAvailable · false) := by
  intro m
  unfold ResidentUSize.internalizeAvailable
  installer

theorem releases : Keeps (ResidentRelease.internalizeReleases · false) := by
  intro m
  unfold ResidentRelease.internalizeReleases
  installer

theorem partialApplications : Keeps (ResidentClosureAllocation.internalizePartialApplications · false) := by
  intro m
  unfold ResidentClosureAllocation.internalizePartialApplications
  installer

theorem natMod_available : Keeps (ResidentNatMod.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
  installer

section
open Fir.Wasm.Emit.ResidentArray (internalizeSelected)
theorem ResidentArray_selected (m : Fir.Wasm.Module) (ds : Array Name) (c : _) :
    Post (fun out => tables out = tables m) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  installer
theorem ResidentArray_internalize : Keeps (ResidentArray.internalize · false) := by
  intro m
  unfold ResidentArray.internalize
  post
  all_goals first | exact ResidentArray_selected _ _ _ | rfl
theorem ResidentArray_internalizeTrusted : Keeps (ResidentArray.internalizeTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeTrusted
  post
  all_goals first | exact ResidentArray_selected _ _ _ | rfl
theorem ResidentArray_internalizeAvailable : Keeps (ResidentArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentArray.internalizeAvailable
  post
  all_goals first | exact ResidentArray_selected _ _ _ | rfl
theorem ResidentArray_internalizeAvailableTrusted : Keeps (ResidentArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeAvailableTrusted
  post
  all_goals first | exact ResidentArray_selected _ _ _ | rfl
end

section
open Fir.Wasm.Emit.ResidentFallback (internalizeSelected)
theorem ResidentFallback_selected (m : Fir.Wasm.Module) (ds : Array Name)  :
    Post (fun out => tables out = tables m) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  installer
theorem ResidentFallback_internalize : Keeps (ResidentFallback.internalize · false) := by
  intro m
  unfold ResidentFallback.internalize
  post
  all_goals first | exact ResidentFallback_selected _ _ | rfl
theorem ResidentFallback_internalizeAvailable : Keeps (ResidentFallback.internalizeAvailable · false) := by
  intro m
  unfold ResidentFallback.internalizeAvailable
  post
  all_goals first | exact ResidentFallback_selected _ _ | rfl
end

section
open Fir.Wasm.Emit.ResidentFixedWidth (internalizeSelected)
theorem ResidentFixedWidth_selected (m : Fir.Wasm.Module) (ds : Array Name)  :
    Post (fun out => tables out = tables m) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  installer
theorem ResidentFixedWidth_internalizeAvailable : Keeps (ResidentFixedWidth.internalizeAvailable · false) := by
  intro m
  unfold ResidentFixedWidth.internalizeAvailable
  post
  all_goals first | exact ResidentFixedWidth_selected _ _ | rfl
end

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  installClosureApplicationGlobals
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (internalizeOperationUnchecked internalizeOperationsUnchecked
  validateOutput RuntimeBinding)

theorem output {a : Array Name × Array (Array AbiKind)} (m : Fir.Wasm.Module) (h : tables m = a) :
    Post (fun out => tables out = a) (validateOutput false m) := by
  unfold validateOutput
  simp only [Bool.false_eq_true, ite_false]
  exact .pure h

theorem getObjTagNat : Keeps (ResidentRuntime.internalizeGetObjTagNat · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetObjTagNat
  post
  all_goals first | exact output _ rfl | rfl

theorem operation (op : RuntimeOp) (n : Name) (f : Fir.Wasm.Function) (m : Fir.Wasm.Module) :
    Post (fun out => tables out = tables m) (internalizeOperationUnchecked op n f m) := by
  unfold internalizeOperationUnchecked
  post
  all_goals rfl

theorem getTag : Keeps (ResidentRuntime.internalizeGetTag · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  post
  rename_i e
  have kept := operation _ _ _ _ _ e
  exact output _ kept

theorem isShared : Keeps (ResidentRuntime.internalizeIsShared · false) := by
  intro m
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  post
  exact output _ (operation _ _ _ _ _ ‹_›)

theorem batch (bs : Array RuntimeBinding) (m : Fir.Wasm.Module) :
    Post (fun out => tables out = tables m) (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure rfl) (fun _ => ?_)
  post
  all_goals rfl

theorem readProjections : Keeps (ResidentRuntime.internalizeReadProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeReadProjections
  post
  exact output _ (batch _ _ _ ‹_›)

theorem closureProjections : Keeps (ResidentRuntime.internalizeClosureProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, tables (if c then installClosureApplicationGlobals m else (m, g)).1 = tables m := by
    intro c g; cases c <;> rfl
  post
  all_goals exact output _ ((batch _ _ _ ‹_›).trans (same _ _))

theorem closureMatches : Keeps (ResidentRuntime.internalizeClosureMatches · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureMatches
  post
  all_goals first
    | rfl
    | rename_i e
      have kept := batch _ _ _ e
      exact output _ kept
end

theorem platform : Keeps (ResidentPlatform.internalizeAvailable · false) := by
  intro m
  unfold ResidentPlatform.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  · unfold ResidentPlatform.internalize
    installer

section
open Fir.Wasm.Emit.ResidentMutation (internalizeBindings Binding.name)
theorem bindings (bs : Array _) (m : Fir.Wasm.Module) :
    Post (fun out => tables out = tables m) (internalizeBindings bs m) := by
  unfold internalizeBindings
  post
  all_goals rfl
theorem setters : Keeps (ResidentMutation.internalizeSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals exact bindings _ _ _ ‹_›
theorem tagSetters : Keeps (ResidentMutation.internalizeTagSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals exact bindings _ _ _ ‹_›
end

section
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching)
theorem literals (p : RuntimeOp → Bool) (m : Fir.Wasm.Module) :
    Post (fun out => tables out = tables m) (internalizeMatching p m false) := by
  unfold internalizeMatching
  installer
theorem immediateNaturals : Keeps (ResidentLiteral.internalizeImmediateNaturals · false) := fun _ => literals _ _
theorem strings : Keeps (ResidentLiteral.internalizeStrings · false) := fun _ => literals _ _
end

theorem boxes (m : Fir.Wasm.Module) (ops : Array RuntimeOp) :
    Post (fun out => tables out = tables m) (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations
  installer
theorem scalarBoxes : Keeps (ResidentScalarBox.internalizeAvailable · false) := fun _ => boxes _ _

section
open Fir.Wasm.Emit.ResidentFloat (internalizeRuntimeOne internalizeRuntime)
theorem float_one (m : Fir.Wasm.Module) (op : RuntimeOp) :
    Post (fun out => tables out = tables m) (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne
  post
  all_goals rfl
theorem fold {ε α : Type} {f : Fir.Wasm.Module → α → Except ε Fir.Wasm.Module}
    (h : ∀ m a, Post (fun out => tables out = tables m) (f m a)) :
    ∀ (xs : List α) (m : Fir.Wasm.Module), Post (fun out => tables out = tables m) (xs.foldlM f m)
  | [], _ => .pure rfl
  | x :: xs, m => by
    rw [List.foldlM_cons]
    exact .bind _ (h m x) fun m' g => fun out e => (fold h xs m' out e).trans g
theorem float_runtime (m : Fir.Wasm.Module) :
    Post (fun out => tables out = tables m) (internalizeRuntime m) := by
  unfold internalizeRuntime
  dsimp only
  rw [← Array.foldlM_toList]
  exact fold float_one _ _
theorem float_strict : Keeps (ResidentFloat.internalize · false) := by
  intro m
  unfold ResidentFloat.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    have kept := float_runtime _ _ ‹internalizeRuntime _ = .ok _›
    exact kept
theorem float_available : Keeps (ResidentFloat.internalizeAvailable · false) := by
  intro m
  unfold ResidentFloat.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | rfl
    | (have kept := float_runtime _ _ ‹internalizeRuntime _ = .ok _›
       exact kept)
end

section
open Fir.Wasm.Emit.ResidentString (internalizeSelected)
theorem ensure (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => tables out = tables m) (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers
  post
  all_goals rfl
theorem string_selected (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => tables out = tables m) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    first
    | rfl
    | (have a := Post.mapError (increments _) _ ‹Except.mapError _ (ResidentReferenceCount.internalizeIncrements _ false) = .ok _›
       have b := Post.mapError (boxes _ _) _ ‹Except.mapError _ (ResidentScalarBox.internalizeOperations _ _ false) = .ok _›
       exact b.trans a)
    | (have b := Post.mapError (boxes _ _) _ ‹Except.mapError _ (ResidentScalarBox.internalizeOperations _ _ false) = .ok _›
       exact b)
    | (have a := Post.mapError (increments _) _ ‹Except.mapError _ (ResidentReferenceCount.internalizeIncrements _ false) = .ok _›
       exact a)
theorem string_strict : Keeps (ResidentString.internalize · false) := fun _ => string_selected _ _
theorem string_available : Keeps (ResidentString.internalizeAvailable · false) := by
  intro m
  unfold ResidentString.internalizeAvailable
  post
  all_goals first | exact string_selected _ _ | rfl
theorem name_available : Keeps (ResidentName.internalizeAvailable · false) := by
  intro m
  unfold ResidentName.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | rfl
    | (have kept := Post.mapError (ensure _ _) _ ‹Except.mapError _ (ResidentString.ensureHelpers _ _) = .ok _›
       exact kept)
theorem hash_available : Keeps (ResidentHash.internalizeAvailable · false) := by
  intro m
  unfold ResidentHash.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | rfl
    | (have kept := Post.mapError (ensure _ _) _ ‹Except.mapError _ (ResidentString.ensureHelpers _ _) = .ok _›
       exact kept)
end

section
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected)
theorem byteArray_selected (m : Fir.Wasm.Module) (ds : Array Name) (c : _) :
    Post (fun out => tables out = tables m) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  installer
theorem byteArray_available : Keeps (ResidentByteArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailable
  post
  all_goals first
    | rfl
    | exact byteArray_selected _ _ _
    | exact fun out e => (byteArray_selected _ _ _ out e).trans (Post.mapError (boxes _ _) _ ‹_›)
theorem byteArray_availableTrusted : Keeps (ResidentByteArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailableTrusted
  post
  all_goals first
    | rfl
    | exact byteArray_selected _ _ _
    | exact fun out e => (byteArray_selected _ _ _ out e).trans (Post.mapError (boxes _ _) _ ‹_›)
end

/-! ## The linker -/

section
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites applySteps applyPersistentPlan
  applyStepsPlanned helperTailCalls requiresMaterializedBodies)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private installPanic_facts from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)
open Fir.Wasm.Emit.ResidentCache (installCacheAwareRewind)
open CompiledAbi (mapError_ok transform_ok)
open FirTalos.HostedSteps (boundOk)

theorem cacheRewind {m out : Fir.Wasm.Module} {n : Nat}
    (ok : installCacheAwareRewind m n = .ok out) : tables out = tables m := by
  unfold installCacheAwareRewind at ok
  peel ok
  all_goals (cases ok; rfl)

theorem cacheSets : Keeps (ResidentCache.internalizeCacheSets · false) := by
  intro m
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | rfl
    | (have kept := cacheRewind ‹installCacheAwareRewind _ _ = .ok _›
       exact kept)

theorem tailCalls {m : Fir.Wasm.Module} {out : TailCall.Result}
    (ok : TailCall.eliminateDirectSelfCalls m false = .ok out) : tables out.module = tables m := by
  unfold TailCall.eliminateDirectSelfCalls at ok
  cases ok
  rfl

/-- No step of the linker changes the closure tables. -/
theorem step (step : ResidentLinker.Step) (m : Fir.Wasm.Module) :
    Post (fun out => tables out = tables m) (applyStep false step m) := by
  cases step <;> unfold applyStep <;> dsimp only
  all_goals first
    | refine HelperExports.transform_post ?_
      with_reducible first
      | exact allocator_install _
      | exact bigNumeric _
      | exact constructors _
      | exact natArithmetic _
      | exact natMod _
      | exact natMod_available _
      | exact natShift _
      | exact numeric _
      | exact numeric_available _
      | exact increments _
      | exact usize _
      | exact ResidentArray_internalize _
      | exact ResidentArray_internalizeTrusted _
      | exact ResidentArray_internalizeAvailable _
      | exact ResidentArray_internalizeAvailableTrusted _
      | exact ResidentFallback_internalize _
      | exact ResidentFallback_internalizeAvailable _
      | exact ResidentFixedWidth_internalizeAvailable _
      | exact getObjTagNat _
      | exact getTag _
      | exact isShared _
      | exact readProjections _
      | exact closureProjections _
      | exact closureMatches _
      | exact platform _
      | exact setters _
      | exact tagSetters _
      | exact immediateNaturals _
      | exact strings _
      | exact releases _
      | exact partialApplications _
      | exact scalarBoxes _
      | exact float_strict _
      | exact float_available _
      | exact string_strict _
      | exact string_available _
      | exact name_available _
      | exact hash_available _
      | exact byteArray_available _
      | exact byteArray_availableTrusted _
      | exact cacheSets _
    | post
      all_goals exact tailCalls (mapError_ok ‹_›)

theorem plainSteps : ∀ (steps : List ResidentLinker.Step) (m : Fir.Wasm.Module),
    Post (fun out => tables out = tables m) (applySteps false steps m)
  | [], m => by rw [applySteps]; exact .pure rfl
  | s :: steps, m => by
    rw [applySteps]
    exact .bind _ (step s m) fun a g => fun out e => (plainSteps steps a out e).trans g

theorem persistent (steps : Array ResidentLinker.Step) (m : Fir.Wasm.Module) :
    Post (fun out => tables out = tables m) (applyPersistentPlan steps m) := by
  intro out ok
  unfold applyPersistentPlan at ok
  peel ok
  all_goals cases ok
  · rfl
  all_goals
    have kept := plainSteps _ _ _ ‹applySteps _ _ _ = .ok _›
    exact kept

theorem plannedSteps (n : Nat) (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m : Fir.Wasm.Module),
      Post (fun out => tables out = tables m) (applyStepsPlanned n steps pending m) := by
  induction steps with
  | nil => intro pending m; rw [applyStepsPlanned]; exact persistent _ _
  | cons s steps ih =>
    intro pending m
    rw [applyStepsPlanned]
    split
    · exact .bind _ (persistent _ _) fun a first => fun out e => (ih _ (helperTailCalls n a) out e).trans first
    split
    · exact .bind _ (persistent _ _) fun a first => .bind _ (step s a)
        fun b second => fun out e => (ih _ _ out e).trans (second.trans first)
    · exact ih _ _

theorem route {m out : Fir.Wasm.Module} {exports : Array Name}
    (ok : CachedExport.route m exports = .ok out) : tables out = tables m := by
  unfold CachedExport.route at ok
  rw [← Array.foldlM_toList] at ok
  refine fold (fun m n out ok => ?_) _ _ _ ok
  unfold routeOne at ok
  peel ok
  all_goals (cases ok; rfl)

theorem prune {m out : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) : tables out = tables m := by
  unfold ResidentDeadCode.pruneToExports at ok
  peel ok
  all_goals (cases ok; rfl)

theorem sourceTails {steps : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : sourceTailCalls steps m = .ok out) : tables out = tables m := by
  rcases ResidentLinker.sourceTailCalls_ok ok with rfl | rfl <;> rfl

theorem linkModule {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (once : policy.validateEachStep = false) (ok : ResidentLinker.linkModule policy m = .ok out) : tables out = tables m := by
  unfold ResidentLinker.linkModule at ok
  rw [once] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := boundOk ok
  have core : ∀ routed s x : Fir.Wasm.Module, tables routed = tables m →
      sourceTailCalls policy.steps (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }
        else { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }) = .ok s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x → tables x = tables m := by
    intro routed s x first tails steps
    refine (plannedSteps _ _ _ _ _ steps).trans ((sourceTails tails).trans (Eq.trans ?_ first))
    split <;> rfl
  split at ok
  case h_2 => cases ok
  cases pub : policy.publicExports with
  | none =>
    simp only [pub] at ok
    obtain ⟨_, h, ok⟩ := boundOk ok; cases h
    obtain ⟨_, _, ok⟩ := boundOk ok
    obtain ⟨s, tails, ok⟩ := boundOk ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, steps, ok⟩ := boundOk ok
    obtain ⟨_, h, ok⟩ := boundOk ok; cases h
    obtain ⟨_, _, ok⟩ := boundOk ok
    cases ok
    exact core m s _ rfl tails steps
  | some exports =>
    simp only [pub] at ok
    obtain ⟨routed, first, ok⟩ := boundOk ok
    obtain ⟨_, _, ok⟩ := boundOk ok
    obtain ⟨s, tails, ok⟩ := boundOk ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, steps, ok⟩ := boundOk ok
    obtain ⟨y, pruned, ok⟩ := boundOk ok
    obtain ⟨_, _, ok⟩ := boundOk ok
    cases ok
    exact (prune (transform_ok pruned)).trans (core routed s x (route (mapError_ok first)) tails steps)

theorem panic {m out : Fir.Wasm.Module} (ok : installPanic m = .ok out) : tables out = tables m := by
  have hF := installPanic_facts ok
  simp [tables, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1]

theorem installFunctions {config : ResidentPanicReport.Config} {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) : tables out = tables m := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  all_goals
    cases ok
    obtain ⟨rfl, _⟩ := CompiledAbi.output_same (by assumption)
    have kept := panic ‹installPanic _ = .ok _›
    exact kept

theorem link {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (once : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) : tables out = tables m := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := boundOk ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := boundOk ok
  obtain ⟨r, last, ok⟩ := boundOk ok
  cases ok
  have reserved : tables out = tables (ResidentPanicReport.installBounds d l) := by
    unfold ResidentPanicReport.reserveRange at last
    peel last
    all_goals (cases last; rfl)
  have bounds : tables (ResidentPanicReport.installBounds d l) = tables l := by
    unfold ResidentPanicReport.installBounds
    dsimp only
    split <;> rfl
  exact reserved.trans (bounds.trans ((linkModule (by exact once) (mapError_ok linked)).trans (installFunctions first)))

/-- The name preparation renames the targets in place and leaves the capture lists alone. -/
theorem prepared (m : Fir.Wasm.Module) :
    (BinaryNames.prepare m).closureDispatch.toList = m.closureDispatch.toList.map (BinaryNames.reference m) ∧
      (BinaryNames.prepare m).closureDescriptors = m.closureDescriptors := by
  refine ⟨BinaryNames.prepare_closureDispatch m, ?_⟩
  unfold BinaryNames.prepare
  dsimp only
  split <;> rfl

/-- **The closure numbers of the binary are those of the lowered program.** The linked module has the
same capture lists in the same order, and the same targets in the same order under their new names. -/
theorem compiled {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    (success : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    art.linked.closureDescriptors = art.source.closureDescriptors ∧
      art.linked.closureDispatch.toList = art.source.closureDispatch.toList.map (BinaryNames.reference art.source) := by
  unfold Fir.Compiler.Contract.compileBinaryArtifact at success
  obtain ⟨source, _, success⟩ := boundOk success
  dsimp only at success
  obtain ⟨⟨linked, d⟩, made, success⟩ := boundOk success
  have same := link rfl (mapError_ok made)
  have shape : art.linked = linked ∧ art.source = source := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at success
    repeat' first
      | split at success
      | cases success
    all_goals exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := shape
  exact ⟨(congrArg Prod.snd same).trans (prepared _).2, by rw [← (prepared _).1]; exact congrArg (·.1.toList) same⟩
end

end FirTalos.Binary.ClosureTables
