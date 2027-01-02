module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.LinkerPlan
public import FirTalos.Binary.CoreHelperStays
public import Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentConstructor
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentLiteral
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentAllocator

/-!
# Function-name growth for allocation-oriented linker steps

These installers preserve incoming function names and add only local helper
names.  The result is quantified over every module accepted by each installer.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Helper Post)
open FirTalos.Linker (bind_ok)

private theorem flatSimple (s : String) : Flat (Name.mkSimple s) := by
  unfold Flat Name.mkSimple
  exact ⟨s, rfl⟩

private theorem flatAllocatorFunctions (frontierIndex : Nat) :
    ∀ f ∈ ResidentAllocator.functions frontierIndex, Flat f.name := by
  intro f member
  have nameMember : f.name ∈ (ResidentAllocator.functions frontierIndex).map (·.name) :=
    Array.mem_map.mpr ⟨f, member, rfl⟩
  simp [ResidentAllocator.functions] at nameMember
  rcases nameMember with h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals exact flatSimple _

section Constructors

open Fir.Wasm.Emit.ResidentConstructor
open private rewriteInstruction from Fir.Wasm.Emit.ResidentConstructor
open Fir.Wasm.Emit.ResidentConstructor (Binding Binding.operation Binding.name Binding.function
  installBinding rewriteFunction)

private theorem constructorFunctionName {ordinal : Nat} {operation : RuntimeOp} {f : Function}
    (made : constructorFunction ordinal operation = .ok f) :
    f.name = constructorName ordinal := by
  cases operation with
  | allocCtor info fields result =>
      unfold constructorFunction at made
      dsimp only at made
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at made
      split at made
      · split at made
        · split at made
          · obtain ⟨_, _, made⟩ := bind_ok made
            cases made
            rfl
          · cases made
        · obtain ⟨_, _, made⟩ := bind_ok made
          obtain ⟨_, _, made⟩ := bind_ok made
          obtain ⟨_, _, made⟩ := bind_ok made
          obtain ⟨_, _, made⟩ := bind_ok made
          obtain ⟨_, _, made⟩ := bind_ok made
          cases made
          rfl
      · cases made
  | _ => unfold constructorFunction at made; cases made

private theorem Growth.listFoldlM {α ε : Type} {base start finish : Array Function}
    {xs : List α} {step : Array Function → α → Except ε (Array Function)}
    (initial : Growth base start)
    (each : ∀ current x next, step current x = .ok next → Growth current next)
    (run : xs.foldlM step start = .ok finish) : Growth base finish := by
  induction xs generalizing start finish with
  | nil =>
      cases run
      exact initial
  | cons x tail ih =>
      rw [List.foldlM_cons] at run
      cases first : step start x with
      | error e => simp only [first, Bind.bind, Except.bind] at run; cases run
      | ok middle =>
          simp only [first, Bind.bind, Except.bind] at run
          exact ih (initial.trans (each start x middle first)) run

private theorem Growth.listFoldlM_mem {α ε : Type} {base start finish : Array Function}
    {xs : List α} {step : Array Function → α → Except ε (Array Function)}
    (initial : Growth base start)
    (each : ∀ current x next, x ∈ xs → step current x = .ok next → Growth current next)
    (run : xs.foldlM step start = .ok finish) : Growth base finish := by
  induction xs generalizing start finish with
  | nil =>
      cases run
      exact initial
  | cons x tail ih =>
      rw [List.foldlM_cons] at run
      cases first : step start x with
      | error e => simp only [first, Bind.bind, Except.bind] at run; cases run
      | ok middle =>
          simp only [first, Bind.bind, Except.bind] at run
          exact ih (initial.trans (each start x middle (by simp) first))
            (fun current y next member result => each current y next (by simp [member]) result) run

theorem Growth.foldlM {α ε : Type} {base start finish : Array Function}
    {xs : Array α} {step : Array Function → α → Except ε (Array Function)}
    (initial : Growth base start)
    (each : ∀ current x next, step current x = .ok next → Growth current next)
    (run : xs.foldlM step start = .ok finish) : Growth base finish := by
  apply Growth.listFoldlM initial each
  rw [Array.foldlM_toList]
  exact run

theorem Growth.foldlM_mem {α ε : Type} {base start finish : Array Function}
    {xs : Array α} {step : Array Function → α → Except ε (Array Function)}
    (initial : Growth base start)
    (each : ∀ current x next, x ∈ xs → step current x = .ok next → Growth current next)
    (run : xs.foldlM step start = .ok finish) : Growth base finish := by
  apply Growth.listFoldlM_mem initial
    (fun current x next member result => each current x next
      (Array.mem_toList_iff.mp member) result)
  rw [Array.foldlM_toList]
  exact run

theorem allocator : Grows (ResidentAllocator.install · false) := by
  intro m
  unfold ResidentAllocator.install
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    simp only [ResidentAllocator.functions]
    apply Growth.append (Growth.refl _)
    · exact flatAllocatorFunctions _

theorem constructors : Grows (ResidentConstructor.internalizeConstructors · false) := by
  intro m
  unfold ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ite_false]
  post
  refine Growth.foldlM_mem ?initial ?each (by assumption)
  · exact Growth.map (Growth.refl _) _ (fun _ => rfl)
  · intro current binding next inBindings successful
    obtain ⟨entry, _entryMem, mapped⟩ := array_mapM_member (by assumption) inBindings
    rcases entry with ⟨operation, ordinal⟩
    have functionName : (Binding.function binding).name = ResidentConstructor.constructorName ordinal := by
      dsimp at mapped
      split at mapped
      · cases mapped
      · cases built : ResidentConstructor.constructorFunction ordinal operation with
        | error e => simp [built] at mapped
        | ok function =>
            simp only [built, Bind.bind, Except.bind] at mapped
            cases mapped
            exact constructorFunctionName built
    change (if current.any (·.name == Binding.name binding) then
        Except.error (ResidentConstructor.LinkError.reservedDeclaration (Binding.name binding))
      else Except.ok (current.push (Binding.function binding))) = .ok next at successful
    split at successful
    · cases successful
    · cases successful
      apply Growth.push (Growth.refl _)
      rw [functionName]
      unfold ResidentConstructor.constructorName
      exact flatSimple _

end Constructors

section ClosureAllocation

open Fir.Wasm.Emit.ResidentClosureAllocation
open private partialApplicationFunctionForKey from Fir.Wasm.Emit.ResidentClosureAllocation
open private collectHelperKeys from Fir.Wasm.Emit.ResidentClosureAllocation
open Fir.Wasm.Emit.ResidentClosureAllocation (Binding Binding.key Binding.name Binding.function
  Binding.mk HelperKey HelperKey.fields HelperKey.result)

private theorem partialApplicationFunctionName
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {ordinal : Nat}
    {fields : Array AbiKind} {result : AbiKind} {function : Function}
    (made : partialApplicationFunction descriptorIndices ordinal fields result = .ok function) :
    function.name = partialApplicationName ordinal := by
  unfold partialApplicationFunction at made
  unfold partialApplicationFunctionForKey at made
  dsimp only at made
  simp only [Bind.bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at made
  split at made
  · cases hdescriptor : descriptorIndices.get? fields with
    | none =>
      rw [hdescriptor] at made
      cases made
    | some descriptorIndex =>
      rw [hdescriptor] at made
      obtain ⟨_, _, made⟩ := bind_ok made
      obtain ⟨_, _, made⟩ := bind_ok made
      obtain ⟨_, _, made⟩ := bind_ok made
      obtain ⟨_, _, made⟩ := bind_ok made
      cases made
      rfl
  · cases made

theorem partialApplications :
    Grows (ResidentClosureAllocation.internalizePartialApplications · false) := by
  intro m
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post
  apply Growth.append
  · exact Growth.map (Growth.refl _) _ (fun _ => rfl)
  · intro function member
    obtain ⟨binding, inBindings, rfl⟩ := Array.mem_map.mp member
    obtain ⟨ordinal, key, atKey, mapped⟩ :=
      FirTalos.Binary.CoreHelperStays.array_mapIdxM_mem (by assumption) |>.2 binding inBindings
    have functionName : (Binding.function binding).name =
        ResidentClosureAllocation.partialApplicationName ordinal := by
      split at mapped
      · cases mapped
      ·
        obtain ⟨generated, built, output⟩ := bind_ok mapped
        have recordEq : Binding.mk key (ResidentClosureAllocation.partialApplicationName ordinal)
            generated = binding := by
          simpa [pure, Except.pure] using output
        cases recordEq
        exact partialApplicationFunctionName built
    simpa only [functionName, ResidentClosureAllocation.partialApplicationName] using
      flatSimple (s!"fir_alloc_closure_{ordinal}")

end ClosureAllocation

section Literals

open Fir.Wasm.Emit.ResidentLiteral
open Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentLiteral
open Fir.Wasm.Emit.ResidentLiteral (naturalFunction stringFunction)
open Fir.Wasm.Emit.ResidentLiteral (Binding Binding.operation Binding.name Binding.function
  Binding.mk installBinding rewriteFunction operationName internalizeMatching)

private theorem naturalFunctionName {name : Name} {value : Nat} {result : AbiKind}
    {function : Function} (made : naturalFunction name value result = .ok function) :
    function.name = name := by
  cases natural : isNaturalLiteral (.literal (.nat value) result) with
  | false => simp [naturalFunction, natural, Bind.bind, Except.bind] at made
  | true =>
      cases immediate : decide (value ≤ maxImmediatePayload) with
      | true =>
        have immediateProp : value ≤ maxImmediatePayload := of_decide_eq_true immediate
        simp [naturalFunction, natural, immediateProp, Bind.bind, Except.bind] at made
        obtain ⟨_, _, made⟩ := bind_ok made
        cases made
        rfl
      | false =>
        have immediateProp : ¬ value ≤ maxImmediatePayload := of_decide_eq_false immediate
        simp [naturalFunction, natural, immediateProp, Bind.bind, Except.bind] at made
        obtain ⟨_, _, made⟩ := bind_ok made
        obtain ⟨_, _, made⟩ := bind_ok made
        cases made
        rfl

private theorem naturalLiteralFunctionName {ordinal : Nat} {value : Nat} {result : AbiKind}
    {function : Function}
    (made : literalFunction ordinal (.literal (.nat value) result) = .ok function) :
    function.name = naturalName ordinal := by
  cases abi : (RuntimeOp.literal (.nat value) result).abiWellFormed with
  | false => simp [literalFunction, abi, Bind.bind, Except.bind] at made
  | true =>
      simp [literalFunction, abi] at made
      simpa [operationName, naturalName] using naturalFunctionName made

theorem immediateNaturals : Grows (ResidentLiteral.internalizeImmediateNaturals · false) := by
  intro m
  unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  refine Growth.foldlM_mem ?initial ?each (by assumption)
  · exact Growth.map (Growth.refl _) _ (fun _ => rfl)
  · intro current binding next inBindings successful
    obtain ⟨entry, _entryMem, mapped⟩ := array_mapM_member (by assumption) inBindings
    rcases entry with ⟨operation, ordinal⟩
    have inOperationsList : operation ∈
        (m.runtimeOperations.filter ResidentLiteral.isNaturalLiteral).toList := by
      change (operation, ordinal) ∈
        ((m.runtimeOperations.filter ResidentLiteral.isNaturalLiteral).toList.zipIdx.toArray) at _entryMem
      have atOperation := List.mem_zipIdx_iff_getElem?.mp (Array.mem_toList_iff.mpr _entryMem)
      exact List.mem_of_getElem? atOperation
    have inOperations : operation ∈
        m.runtimeOperations.filter ResidentLiteral.isNaturalLiteral :=
      Array.mem_toList_iff.mp inOperationsList
    have natural : ResidentLiteral.isNaturalLiteral operation = true :=
      (Array.mem_filter.mp inOperations).2
    have functionName : (Binding.function binding).name = ResidentLiteral.naturalName ordinal := by
      cases operation with
      | literal value result =>
        cases value with
        | nat value =>
          split at mapped
          · cases mapped
          · obtain ⟨generated, built, output⟩ := bind_ok mapped
            have recordEq : Binding.mk (.literal (.nat value) result)
                (operationName ordinal (.literal (.nat value) result)) generated = binding := by
              simpa [pure, Except.pure] using output
            cases recordEq
            exact naturalLiteralFunctionName built
        | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural,
            ResidentLiteral.isBigNatural] at natural
      | _ => simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural,
          ResidentLiteral.isBigNatural] at natural
    change (if current.any (·.name == Binding.name binding) then
        Except.error (ResidentLiteral.LinkError.reservedDeclaration (Binding.name binding))
      else Except.ok (current.push (Binding.function binding))) = .ok next at successful
    split at successful
    · cases successful
    · cases successful
      apply Growth.push (Growth.refl _)
      rw [functionName]
      unfold ResidentLiteral.naturalName
      exact flatSimple _

end Literals

section ScalarBoxes

open Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (uint32DecEqFunction uint32DecEqName)
open private rewriteInstruction exactObjectResultAlias from Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (runtimeName? runtimeFunction installBinding Binding
  Binding.operation Binding.name Binding.function Binding.mk)

private theorem scalarRuntimeFunctionName {operation : RuntimeOp} {name : Name} {function : Function}
    (nameRun : runtimeName? operation = some name)
    (functionRun : runtimeFunction operation = .ok function) : function.name = name := by
  cases operation with
  | box scalar result =>
      cases scalar <;> cases result <;>
        simp [runtimeName?, runtimeFunction] at nameRun functionRun
      all_goals
        cases functionRun
        simp_all [ResidentScalarBox.boxUInt8Function, ResidentScalarBox.boxUInt8Name,
          ResidentScalarBox.boxUInt16Function, ResidentScalarBox.boxUInt16Name,
          ResidentScalarBox.boxUInt16TaggedFunction, ResidentScalarBox.boxUInt16TaggedName,
          ResidentScalarBox.boxUInt32Function, ResidentScalarBox.boxUInt32Name,
          ResidentScalarBox.boxUInt64Function, ResidentScalarBox.boxUInt64Name,
          ResidentScalarBox.boxUInt64ObjectFunction, ResidentScalarBox.boxUInt64ObjectName,
          ResidentScalarBox.boxUSizeFunction, ResidentScalarBox.boxUSizeName,
          exactObjectResultAlias]
  | unbox scalar =>
      cases scalar <;> simp [runtimeName?, runtimeFunction] at nameRun functionRun
      all_goals
        cases functionRun
        simp_all [ResidentScalarBox.unboxUInt8Function, ResidentScalarBox.unboxUInt8Name,
          ResidentScalarBox.unboxUInt16Function, ResidentScalarBox.unboxUInt16Name,
          ResidentScalarBox.unboxUInt32Function, ResidentScalarBox.unboxUInt32Name,
          ResidentScalarBox.unboxUInt64Function, ResidentScalarBox.unboxUInt64Name,
          ResidentScalarBox.unboxUSizeFunction, ResidentScalarBox.unboxUSizeName]
  | _ => simp [runtimeName?] at nameRun functionRun

private theorem scalarBindingValid {module : Module} {operation : RuntimeOp} :
    Post (fun binding : Binding =>
      Flat (Binding.name binding) ∧ (Binding.function binding).name = Binding.name binding)
    (do
      let some name := runtimeName? operation |
        throw ResidentScalarBox.LinkError.unsupportedOperation
      if module.imports.any (·.declaration? == some name) then
        throw (ResidentScalarBox.LinkError.reservedDeclaration name)
      return Binding.mk operation name (← runtimeFunction operation)) := by
  post
  rename_i _ name nameRun _ function functionRun
  exact ⟨flat_of_helper (HelperExports.box_helper nameRun),
    scalarRuntimeFunctionName nameRun functionRun⟩

private theorem scalarInstallBindingGrows {functions : Array Function} {binding : Binding}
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

private theorem scalarBoxCoreGrows {module : Module} {bindings functions : Array _}
    (mapped : (module.runtimeOperations.filter (fun operation =>
      (runtimeName? operation).isSome)).mapM (fun operation => do
        let some name := runtimeName? operation |
          throw ResidentScalarBox.LinkError.unsupportedOperation
        if module.imports.any (·.declaration? == some name) then
          throw (ResidentScalarBox.LinkError.reservedDeclaration name)
        return Binding.mk operation name (← runtimeFunction operation)) = .ok bindings)
    (folded : bindings.foldlM installBinding
      (module.functions.map fun function =>
        { function with body := function.body.map (rewriteInstruction bindings) }) = .ok functions) :
    Growth module.functions functions := by
  have bindingsValid : ∀ binding ∈ bindings,
      Flat (Binding.name binding) ∧ (Binding.function binding).name = Binding.name binding := by
    intro binding member
    obtain ⟨operation, _member, made⟩ := array_mapM_member mapped member
    exact (scalarBindingValid (module := module) (operation := operation)) binding made
  have initial : Growth module.functions
      (module.functions.map fun function =>
        { function with body := function.body.map (rewriteInstruction bindings) }) :=
    Growth.map (Growth.refl _) _ (fun _ => rfl)
  exact Growth.foldlM_mem initial
    (fun current binding next member result =>
      scalarInstallBindingGrows (bindingsValid binding member).1
        (bindingsValid binding member).2 result) folded

theorem scalarBoxesAvailable : Grows (ResidentScalarBox.internalizeAvailable · false) := by
  intro module
  unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    first
    | apply Growth.push
      · exact scalarBoxCoreGrows (by assumption) (by assumption)
      · simp [Flat, ResidentScalarBox.uint32DecEqFunction, ResidentScalarBox.uint32DecEqName]
    | exact scalarBoxCoreGrows (by assumption) (by assumption)

end ScalarBoxes

end FirTalos.Binary.ExternalNames
