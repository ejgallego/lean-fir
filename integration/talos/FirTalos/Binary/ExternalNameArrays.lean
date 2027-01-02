module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.ExternalNameCallSite
public import Fir.Wasm.Emit.ResidentArray
public import Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentByteArray

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open HelperExports (Post)




private theorem bind_ok {ε α β : Type} {left : Except ε α} {next : α → Except ε β}
    {out : β} (ok : left >>= next = .ok out) :
    ∃ value, left = .ok value ∧ next value = .ok out := by
  cases left with
  | error e => simp [Bind.bind, Except.bind] at ok
  | ok value => exact ⟨value, rfl, by simpa [Bind.bind, Except.bind] using ok⟩

private theorem mapError_success {ε δ α : Type} {x : Except ε α} {f : ε → δ}
    {out : α} (h : x.mapError f = .ok out) : x = .ok out := by
  cases x with
  | error e => simp at h
  | ok value => simpa using h

section ArrayImpl
open Fir.Wasm.Emit.ResidentArray (allocateEmptyFunction allocateListConsFunction
  allocateEmptyName allocateListConsName swapElementsName emptyWithCapacityFunction
  mkEmptyFunction replicateFunction mkFunction externalName)
open private trustedCalls rewriteInstruction usetFunctionFor setFunctionFor setBangFunctionFor
  toListFunctionFor emptyWrapper
  from Fir.Wasm.Emit.ResidentArray
open Fir.Wasm.Emit.ResidentArray (swapDecodedElementsFunction sizeFunctionFor usizeFunctionFor
  getBorrowedFunctionFor getFunctionFor ugetBorrowedFunctionFor ugetFunctionFor pushFunctionFor
  popFunctionFor swapFunctionFor)
open Fir.Wasm.Emit.ResidentArray (internalizeSelected functionsFor getBangFunction)

private theorem array_function_names_flat :
    ∀ f ∈ functionsFor trustedCalls, Flat f.name := by
  intro f member
  simp only [functionsFor, Array.mem_def, List.mem_cons, List.not_mem_nil] at member
  simp only [or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h
  all_goals subst f
  all_goals simp [Flat, trustedCalls, allocateEmptyFunction, allocateListConsFunction,
    allocateEmptyName, allocateListConsName, swapElementsName, emptyWrapper,
    swapDecodedElementsFunction, sizeFunctionFor, usizeFunctionFor, getBangFunction,
    emptyWithCapacityFunction, mkEmptyFunction, getBorrowedFunctionFor, getFunctionFor,
    ugetBorrowedFunctionFor, ugetFunctionFor, pushFunctionFor, popFunctionFor,
    usetFunctionFor, setFunctionFor, setBangFunctionFor, swapFunctionFor,
    replicateFunction, mkFunction, toListFunctionFor, externalName]
private theorem array_link_shape_grows {m : Module} {fs : Array Function}
    {rewrites : Array ResidentCallSite.Rewrite} {declarations names : Array Name}
    (source : ResidentCallSite.rewriteModuleFunctions rewrites m = .ok fs)
    (flat : ∀ f ∈ (functionsFor trustedCalls).filter (fun f => names.contains f.name),
      Flat f.name) :
    Growth m.functions
      ((fs.map fun function =>
        { function with body := function.body.map (rewriteInstruction
          declarations) }) ++
        (functionsFor trustedCalls).filter (fun f => names.contains f.name)) := by
  apply Growth.append
  · exact (callSiteRewrite_grows source).map _ (by intro; rfl)
  · exact flat

private theorem internalizeSelected_grows (declarations : Array Name) :
    Grows (fun m => internalizeSelected m declarations trustedCalls false) := by
  intro m
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    rename_i allocOk memOk pNumeric numericOk pOwnership ownershipOk pReserved reservedOk
      pDecls declarationsOk fs rewriteOk
    have source := mapError_success pDecls
    exact array_link_shape_grows source (by
      intro function member
      exact array_function_names_flat function (Array.mem_filter.mp member).1)

private theorem array_availableTrusted_grows :
    Grows (ResidentArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeAvailableTrusted
  post
  exact internalizeSelected_grows _ m
end ArrayImpl


section ScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (unboxUInt8Name unboxUInt8Function
  uint32DecEqFunction uint32DecEqName)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (runtimeName? runtimeFunction installBinding Binding
  Binding.name Binding.function)

private theorem unboxUInt8_bindings_valid {m : Module} {bindings : Array Binding}
    (mapped : #[RuntimeOp.unbox .uint8].mapM (fun operation => do
      let some name := runtimeName? operation | throw ResidentScalarBox.LinkError.unsupportedOperation
      if m.imports.any (·.declaration? == some name) then
        throw (ResidentScalarBox.LinkError.reservedDeclaration name)
      return Binding.mk operation name (← runtimeFunction operation)) = .ok bindings) :
    ∀ binding ∈ bindings, Flat (Binding.name binding) ∧ (Binding.function binding).name = Binding.name binding := by
  simp [runtimeName?, runtimeFunction] at mapped
  obtain ⟨result, run, bindingsEq⟩ := mapped
  subst bindings
  by_cases present : ∃ i, ∃ h : i < m.imports.size,
      m.imports[i].declaration? = some ResidentScalarBox.unboxUInt8Name
  · simp [present] at run
  · have equal : result = Binding.mk (.unbox .uint8) ResidentScalarBox.unboxUInt8Name
        ResidentScalarBox.unboxUInt8Function := by
      have e : (Except.ok result : Except ResidentScalarBox.LinkError Binding) =
          Except.ok (Binding.mk (.unbox .uint8) ResidentScalarBox.unboxUInt8Name
            ResidentScalarBox.unboxUInt8Function) := by
        simpa [present, pure, Except.pure] using run.symm
      injection e
    subst result
    intro binding member
    have memberEq : binding = Binding.mk (.unbox .uint8) ResidentScalarBox.unboxUInt8Name
        ResidentScalarBox.unboxUInt8Function := by
      simpa using member
    subst binding
    constructor
    · exact ⟨"fir_unbox_uint8", rfl⟩
    · rfl

private theorem installBinding_grows {functions : Array Function} {binding : Binding}
    {out : Array Function} (flat : Flat (Binding.name binding))
    (sameName : (Binding.function binding).name = (Binding.name binding))
    (run : installBinding functions binding = .ok out) : Growth functions out := by
  unfold installBinding at run
  cases found : functions.find? (·.name == (Binding.name binding)) with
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

private theorem installBindingList_grows {bindings : List Binding}
    {functions out : Array Function}
    (flat : ∀ binding ∈ bindings, Flat (Binding.name binding) ∧
      (Binding.function binding).name = (Binding.name binding))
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
      (Binding.function binding).name = (Binding.name binding))
    (run : bindings.foldlM installBinding functions = .ok out) : Growth functions out := by
  rw [← Array.foldlM_toList] at run
  exact installBindingList_grows
    (fun binding member => flat binding (Array.mem_toList_iff.mp member)) run

private theorem scalarBoxCore_grows {m : Module} {bindings functions : Array _}
    (mapped : #[RuntimeOp.unbox .uint8].mapM (fun operation => do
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
    (unboxUInt8_bindings_valid mapped) folded)

private theorem scalarUnboxUInt8_grows :
    Grows (fun m => ResidentScalarBox.internalizeOperations m #[.unbox .uint8] false) := by
  intro m
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    first
    | apply Growth.push
      · exact scalarBoxCore_grows (by assumption) (by assumption)
      · simp [Flat, ResidentScalarBox.uint32DecEqFunction, ResidentScalarBox.uint32DecEqName]
    | exact scalarBoxCore_grows (by assumption) (by assumption)
end ScalarBox

namespace ByteArrayImpl
open Fir.Wasm.Emit.ResidentByteArray (validateName expectedAllocationName allocateName
  retypeObjectName decodeNatural32Name copyBytesName releaseConsumedName
  validateFunction expectedAllocationFunction allocateFunction retypeObjectFunction
  decodeNatural32Function copyBytesFunction mkFunction emptyWithCapacityFunction externalName)
open private rewriteInstruction getFunctionFor sizeFunctionFor from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (releaseConsumedFunctionFor ugetFunctionFor
  wideSetFunctionFor pushFunctionFor pushUInt64LEFunctionFor copySliceFunctionFor)
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected functionsFor trustedCalls)

private theorem byteArray_function_names_flat :
    ∀ f ∈ functionsFor trustedCalls, Flat f.name := by
  intro f member
  simp only [functionsFor, Array.mem_def, List.mem_cons, List.not_mem_nil] at member
  simp only [or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h
  all_goals subst f
  all_goals simp [Flat, trustedCalls, validateName, expectedAllocationName, allocateName,
    retypeObjectName, decodeNatural32Name, copyBytesName, releaseConsumedName,
    ResidentByteArray.validateFunction, expectedAllocationFunction, allocateFunction, retypeObjectFunction,
    decodeNatural32Function, copyBytesFunction, releaseConsumedFunctionFor,
    getFunctionFor, ugetFunctionFor, wideSetFunctionFor, pushFunctionFor,
    pushUInt64LEFunctionFor, copySliceFunctionFor, sizeFunctionFor, mkFunction,
    emptyWithCapacityFunction, externalName]

private theorem byteArray_internalizeSelected_grows (declarations : Array Name) :
    Grows (fun m => internalizeSelected m declarations trustedCalls false) := by
  intro m
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    apply Growth.append
    · exact (Growth.refl m.functions).map _ (by intro; rfl)
    · intro function member
      exact byteArray_function_names_flat function (Array.mem_filter.mp member).1

private theorem byteArray_availableTrusted_grows :
    Grows (ResidentByteArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailableTrusted
  post
  case refine_1 => exact Growth.refl _
  case refine_2.refine_1 => exact byteArray_internalizeSelected_grows _ _
  case refine_2.refine_2 =>
    rename_i nonempty needsUnbox middle scalarOut
    have firstGrowth : Growth m.functions middle.functions :=
      scalarUnboxUInt8_grows m middle (mapError_success scalarOut)
    intro out result
    exact firstGrowth.trans (byteArray_internalizeSelected_grows
      (ResidentByteArray.externalDeclarations.filter fun declaration =>
        m.imports.any (·.declaration? == some declaration)) middle out result)
end ByteArrayImpl



section LinkerSteps
open Fir.Wasm.Emit.ResidentLinker (applyStep transform)

theorem arraysTrustedAvailable : Grows (applyStep false .arraysTrustedAvailable) := by
  change Grows (fun m => transform "available trusted Array operations"
    (ResidentArray.internalizeAvailableTrusted · false) m)
  exact Grows.mapError array_availableTrusted_grows _

theorem byteArraysTrustedAvailable : Grows (applyStep false .byteArraysTrustedAvailable) := by
  change Grows (fun m => transform "available trusted ByteArray operations"
    (ResidentByteArray.internalizeAvailableTrusted · false) m)
  exact Grows.mapError ByteArrayImpl.byteArray_availableTrusted_grows _
end LinkerSteps

end FirTalos.Binary.ExternalNames
