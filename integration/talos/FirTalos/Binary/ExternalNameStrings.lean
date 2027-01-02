module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.ExternalNameMutation
public import FirTalos.Binary.HelperStays
import all Fir.Wasm.Emit.ResidentLiteral
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentFallback
import all Fir.Wasm.Emit.ResidentName
import all Fir.Wasm.Emit.ResidentString

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open HelperExports (Post)
open FirTalos.Binary.HelperStays (mapM_every)
open FirTalos.Linker (bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applyStep transform)
section LiteralWork
open Fir.Wasm.Emit.ResidentLiteral (naturalFunction stringFunction)
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching operationName rewriteFunction
  installBinding Binding Binding.operation Binding.name Binding.function)

private theorem literalFunction_name {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (ok : ResidentLiteral.literalFunction ordinal op = .ok f) :
    f.name = operationName ordinal op := by
  unfold ResidentLiteral.literalFunction at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases op with
    | literal lit res =>
      cases lit with
      | nat val =>
        unfold naturalFunction at ok
        simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at ok
        split at ok
        · split at ok
          · obtain ⟨_, _, ok⟩ := bind_ok ok
            cases ok
            rfl
          · obtain ⟨_, _, ok⟩ := bind_ok ok
            obtain ⟨_, _, ok⟩ := bind_ok ok
            cases ok
            rfl
        · cases ok
      | str val =>
        unfold stringFunction at ok
        simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at ok
        split at ok
        · obtain ⟨_, _, ok⟩ := bind_ok ok
          obtain ⟨_, _, ok⟩ := bind_ok ok
          cases ok
          rfl
        · cases ok
      | _ => cases ok
    | _ => cases ok
  · cases ok

private theorem installBinding_growth {a b : Array Function} {binding : Binding}
    (flat : Flat (Binding.function binding).name)
    (run : installBinding a binding = .ok b) : Growth a b := by
  unfold installBinding at run
  split at run
  · cases run
  · cases run
    exact .push (.refl _) flat

private theorem install_fold_growth : ∀ (xs : List Binding)
    (_flat : ∀ b ∈ xs, ∀ a out, installBinding a b = .ok out → Growth a out)
    (a out : Array Function), xs.foldlM installBinding a = .ok out → Growth a out
  | [], _, a, out, run => by cases run; exact .refl _
  | binding :: xs, flat, a, out, run => by
      rw [List.foldlM_cons] at run
      obtain ⟨middle, first, rest⟩ := bind_ok run
      exact (flat binding (by simp) a middle first).trans
        (install_fold_growth xs (fun b member => flat b (by simp [member])) middle out rest)

private theorem literal_strings_growth (m : Fir.Wasm.Module) :
    Post (fun out => Growth m.functions out.functions)
      (ResidentLiteral.internalizeStrings m false) := by
  unfold ResidentLiteral.internalizeStrings internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i allocatorPresent memoryCompatible bindings made functions installed
  let names := bindings.foldl
    (init := Std.HashMap.emptyWithCapacity bindings.size)
    (fun names binding => names.insert (Binding.operation binding) (Binding.name binding))
  let base := m.functions.map (rewriteFunction names)
  have flat : ∀ b ∈ bindings, Flat (Binding.function b).name := by
    refine mapM_every made (fun pair mem => ?_)
    rcases pair with ⟨operation, ordinal⟩
    intro binding result
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at result
    split at result
    · cases result
    · cases madeFunction : ResidentLiteral.literalFunction ordinal operation with
      | error err => simp [madeFunction] at result
      | ok function =>
          simp only [madeFunction] at result
          cases result
          apply flat_of_helper
          have named := literalFunction_name madeFunction
          rw [named]
          exact HelperExports.literal_helper ordinal operation
  have initial : Growth m.functions base :=
    (Growth.refl _).map _ (by intro function; simp [rewriteFunction])
  rw [← Array.foldlM_toList] at installed
  have folded := install_fold_growth bindings.toList
    (fun binding member current next run =>
      installBinding_growth (flat binding (Array.mem_toList_iff.mp member)) run)
    base functions installed
  exact initial.trans folded

theorem stringLiterals : Grows (applyStep false .stringLiterals) := by
  intro m
  unfold applyStep
  exact HelperExports.transform_post (literal_strings_growth m)
end LiteralWork

namespace StringPrerequisites

open Fir.Wasm.Emit.ResidentScalarBox (unboxUInt32Name unboxUInt32Function
  uint32DecEqName uint32DecEqFunction)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (runtimeName? runtimeFunction installBinding Binding
  Binding.name Binding.function)

private theorem unboxUInt32_bindings_valid {m : Fir.Wasm.Module} {bindings : Array Binding}
    (mapped : #[RuntimeOp.unbox .uint32].mapM (fun operation => do
      let some name := runtimeName? operation | throw ResidentScalarBox.LinkError.unsupportedOperation
      if m.imports.any (·.declaration? == some name) then
        throw (ResidentScalarBox.LinkError.reservedDeclaration name)
      return Binding.mk operation name (← runtimeFunction operation)) = .ok bindings) :
    ∀ binding ∈ bindings, Flat (Binding.name binding) ∧
      (Binding.function binding).name = Binding.name binding := by
  simp [runtimeName?, runtimeFunction] at mapped
  obtain ⟨result, run, bindingsEq⟩ := mapped
  subst bindings
  by_cases present : ∃ i, ∃ h : i < m.imports.size,
      m.imports[i].declaration? = some unboxUInt32Name
  · simp [present] at run
  · have equal : result = Binding.mk (.unbox .uint32) unboxUInt32Name unboxUInt32Function := by
      have e : (Except.ok result : Except ResidentScalarBox.LinkError Binding) =
          Except.ok (Binding.mk (.unbox .uint32) unboxUInt32Name unboxUInt32Function) := by
        simpa [present, pure, Except.pure] using run.symm
      injection e
    subst result
    intro binding member
    have memberEq : binding = Binding.mk (.unbox .uint32) unboxUInt32Name unboxUInt32Function := by
      simpa using member
    subst binding
    constructor
    · exact ⟨"fir_unbox_uint32", rfl⟩
    · rfl

private theorem installBinding_grows {functions : Array Function} {binding : Binding}
    {out : Array Function} (flat : Flat (Binding.name binding))
    (sameName : (Binding.function binding).name = Binding.name binding)
    (run : installBinding functions binding = .ok out) : Growth functions out := by
  unfold installBinding at run
  cases found : functions.find? (·.name == Binding.name binding) with
  | none =>
      simp [found] at run
      cases run
      exact Growth.push (Growth.refl _) (by simpa [sameName] using flat)
  | some existing =>
      by_cases same : existing == Binding.function binding
      · simp [found, same] at run
        cases run
        exact Growth.refl _
      · simp [found, same] at run

private theorem installBindings_grow {bindings : List Binding}
    {functions out : Array Function}
    (flat : ∀ binding ∈ bindings, Flat (Binding.name binding) ∧
      (Binding.function binding).name = Binding.name binding)
    (run : bindings.foldlM installBinding functions = .ok out) : Growth functions out := by
  induction bindings generalizing functions with
  | nil => simp at run; cases run; exact Growth.refl _
  | cons binding rest ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨middle, first, more⟩ := bind_ok run
      exact (installBinding_grows (flat binding (by simp)).1
          (flat binding (by simp)).2 first).trans
        (ih (fun next member => flat next (by simp [member])) more)

private theorem installBindingArray_grows {bindings : Array Binding}
    {functions out : Array Function}
    (flat : ∀ binding ∈ bindings, Flat (Binding.name binding) ∧
      (Binding.function binding).name = Binding.name binding)
    (run : bindings.foldlM installBinding functions = .ok out) : Growth functions out := by
  rw [← Array.foldlM_toList] at run
  exact installBindings_grow
    (fun binding member => flat binding (Array.mem_toList_iff.mp member)) run

private theorem scalarBoxCore_grows {m : Fir.Wasm.Module} {bindings : Array Binding}
    {functions : Array Function}
    (mapped : #[RuntimeOp.unbox .uint32].mapM (fun operation => do
      let some name := runtimeName? operation | throw ResidentScalarBox.LinkError.unsupportedOperation
      if m.imports.any (·.declaration? == some name) then
        throw (ResidentScalarBox.LinkError.reservedDeclaration name)
      return Binding.mk operation name (← runtimeFunction operation)) = .ok bindings)
    (folded : bindings.foldlM installBinding
        (m.functions.map fun function =>
          { function with body := function.body.map (rewriteInstruction bindings) }) =
        .ok functions) : Growth m.functions functions := by
  have base : Growth m.functions
      (m.functions.map fun function =>
        { function with body := function.body.map (rewriteInstruction bindings) }) :=
    (Growth.refl _).map _ (by intro; rfl)
  exact base.trans (installBindingArray_grows
    (unboxUInt32_bindings_valid mapped) folded)

private theorem uint32DecEq_flat : Flat uint32DecEqName := by
  change Flat (.str .anonymous "fir_ext_UInt32_decEq")
  exact ⟨"fir_ext_UInt32_decEq", rfl⟩

theorem scalarUnboxUInt32_grows :
    Grows (fun m => ResidentScalarBox.internalizeOperations m #[.unbox .uint32] false) := by
  intro m
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    first
    | apply Growth.push
      · exact scalarBoxCore_grows (by assumption) (by assumption)
      · exact uint32DecEq_flat
    | exact scalarBoxCore_grows (by assumption) (by assumption)

end StringPrerequisites

namespace FallbackProof

open private rewriteFunction from Fir.Wasm.Emit.ResidentFallback
open Fir.Wasm.Emit.ResidentFallback (internalizeSelected)

private theorem fallback_function_flat :
    ∀ f ∈ ResidentFallback.functions, Flat f.name := by
  intro f member
  have same : f = ResidentFallback.panicFunction := by
    simpa [ResidentFallback.functions] using member
  subst f
  apply flat_of_helper
  unfold ResidentFallback.panicFunction ResidentFallback.externalName
  helper

private theorem fallback_selected_growth (m : Fir.Wasm.Module) (declarations : Array Name) :
    Post (fun out => Growth m.functions out.functions)
      (internalizeSelected m declarations false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  refine Growth.append ?_ ?_
  · exact (Growth.refl _).map (rewriteFunction declarations) (by intro function; rfl)
  · intro function member
    exact fallback_function_flat function (Array.mem_filter.mp member).1

end FallbackProof

namespace StringHelpers

open Fir.Wasm.Emit.ResidentString (implementationHelperNames)

set_option maxHeartbeats 850000 in
theorem ensure_growth (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Growth m.functions out.functions)
      (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers
  post
  all_goals first
    | exact Growth.refl _
    | refine Growth.append (Growth.refl m.functions) ?_
      intro function member
      rcases Array.mem_append.mp member with internal | external
      · first
        | simp at internal
        | exact flat_of_helper (HelperExports.string_internalFunctions function internal)
      · have selected := (Array.mem_filter.mp external).2
        simp only [Bool.and_eq_true] at selected
        exact flat_of_helper (HelperExports.string_names ds function.name
          (Array.contains_iff_mem.mp selected.1))

end StringHelpers

namespace NameHelpers

open private rewriteInstruction from Fir.Wasm.Emit.ResidentName

private def rewriteFunction (function : Function) : Function :=
  { function with body := function.body.map rewriteInstruction }

private theorem name_function_flat : Flat ResidentName.beqFunction.name := by
  apply flat_of_helper
  unfold ResidentName.beqFunction ResidentName.helperName
  helper

set_option maxHeartbeats 850000 in
private theorem name_growth (m : Fir.Wasm.Module) :
    Post (fun out => Growth m.functions out.functions)
      (ResidentName.internalizeAvailable m false) := by
  unfold ResidentName.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact Growth.refl _
    | rename_i memoryOk hasImports signatureOk ensured ensureMap hasNatDecEq noReservation
      have ensurePost : Post (fun out => Growth m.functions out.functions)
          ((ResidentString.ensureHelpers m #[`String.decEq]).mapError
            ResidentName.LinkError.stringHelpers) :=
        Post.mapError (StringHelpers.ensure_growth m #[`String.decEq])
      have ensureGrowth := ensurePost ensured ensureMap
      have finalGrowth : Growth ensured.functions
          ((ensured.functions.map rewriteFunction).push ResidentName.beqFunction) := by
        exact ((Growth.refl _).map rewriteFunction (by intro function; rfl)).push
          name_function_flat
      exact ensureGrowth.trans finalGrowth

end NameHelpers

theorem nameAvailable : Grows (applyStep false .nameAvailable) := by
  intro m
  unfold applyStep
  exact HelperExports.transform_post (NameHelpers.name_growth m)

theorem fallbacksAvailable : Grows (applyStep false .fallbacksAvailable) := by
  intro m
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentFallback.internalizeAvailable
  post
  all_goals first
    | exact Growth.refl _
    | exact FallbackProof.fallback_selected_growth _ _

namespace StringAvailableProof

open private rewriteFunction from Fir.Wasm.Emit.ResidentString
open Fir.Wasm.Emit.ResidentString (internalizeSelected implementationHelperNames)

private theorem mapError_success {ε δ α : Type} {x : Except ε α} {f : ε → δ}
    {out : α} (run : x.mapError f = .ok out) : x = .ok out := by
  cases x with
  | error e => simp at run
  | ok value => simpa using run

set_option maxHeartbeats 850000 in
private theorem selected_append_growth (m : Fir.Wasm.Module) (ds : Array Name) :
    Growth m.functions
      ((m.functions.map (rewriteFunction ds)) ++ ResidentString.internalFunctions ++
        ResidentString.externalFunctions.filter
          (fun function => (implementationHelperNames ds).contains function.name)) := by
  have mapped : Growth m.functions (m.functions.map (rewriteFunction ds)) :=
    Growth.map (Growth.refl m.functions) (rewriteFunction ds) (by intro function; rfl)
  have withInternal : Growth m.functions
      ((m.functions.map (rewriteFunction ds)) ++ ResidentString.internalFunctions) :=
    Growth.append mapped (by
      intro function member
      exact flat_of_helper (HelperExports.string_internalFunctions function member))
  exact Growth.append withInternal (by
    intro function member
    have selected : function.name ∈ implementationHelperNames ds :=
      Array.contains_iff_mem.mp (Array.mem_filter.mp member).2
    exact flat_of_helper (HelperExports.string_names ds function.name selected))

set_option maxHeartbeats 850000 in
private theorem selected_growth (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Growth m.functions out.functions)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine Growth.trans ?_ (selected_append_growth _ ds)
    first
    | exact Growth.refl _
    | exact increments m _ (mapError_success (by assumption))
    | exact StringPrerequisites.scalarUnboxUInt32_grows m _ (mapError_success (by assumption))
    | exact (increments m _ (mapError_success (by assumption))).trans
        (StringPrerequisites.scalarUnboxUInt32_grows _ _ (mapError_success (by assumption)))

end StringAvailableProof

theorem stringOperationsAvailable : Grows (ResidentString.internalizeAvailable · false) := by
  intro m
  unfold ResidentString.internalizeAvailable
  dsimp only
  split
  · intro out ok; cases ok; exact Growth.refl _
  · exact StringAvailableProof.selected_growth _ _

end FirTalos.Binary.ExternalNames
