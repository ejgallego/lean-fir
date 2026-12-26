import FirTalos.Binary.ExternalNameGrowth
import FirTalos.Binary.HelperExports
import FirTalos.Binary.DecrementPlaced
import Fir.Wasm.Emit.ResidentMutation
import Fir.Wasm.Emit.ResidentReferenceCount
import Fir.Wasm.Emit.ResidentRelease
import Fir.Wasm.Emit.ResidentCache

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm
open Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open private internalizeBindings Binding Binding.mk Binding.function Binding.name Binding.operation
  from Fir.Wasm.Emit.ResidentMutation

private def bindingFunction (binding : Binding) : Function := by
  rcases binding with ⟨operation, name, function⟩
  exact function

private theorem setterName_flat (ordinal : Nat) :
    Flat (ResidentMutation.setterName ordinal) := by
  unfold Flat ResidentMutation.setterName
  exact ⟨_, rfl⟩

open private objectSetFunction scalarSetFunction from Fir.Wasm.Emit.ResidentMutation

private theorem objectSetFunction_flat {ordinal index : Nat} {field : AbiKind} {fn : Function}
    (made : ResidentMutation.setterFunction ordinal (.objectSet index field) = .ok fn) :
    Flat fn.name := by
  simp only [ResidentMutation.setterFunction] at made
  split at made
  · unfold objectSetFunction at made
    peel made
    simp only [pure, Except.pure] at made
    injection made with fnEq
    subst fn
    exact setterName_flat ordinal
  · simp [Bind.bind, Except.bind] at made

private theorem scalarSetFunction_flat {ordinal width offset : Nat} {field : AbiKind}
    {fn : Function}
    (made : ResidentMutation.setterFunction ordinal (.scalarSet width offset field) = .ok fn) :
    Flat fn.name := by
  simp only [ResidentMutation.setterFunction] at made
  split at made
  · unfold scalarSetFunction at made
    peel made
    simp only [pure, Except.pure] at made
    injection made with fnEq
    subst fn
    exact setterName_flat ordinal
  · simp [Bind.bind, Except.bind] at made

private theorem setterFunction_flat {ordinal : Nat} {operation : RuntimeOp} {fn : Function}
    (made : ResidentMutation.setterFunction ordinal operation = .ok fn) : Flat fn.name := by
  cases operation with
  | objectSet index field => exact objectSetFunction_flat made
  | scalarSet width offset field => exact scalarSetFunction_flat made
  | _ =>
      simp only [ResidentMutation.setterFunction] at made
      split at made <;> simp [Bind.bind, Except.bind] at made

private theorem tagSetterFunction_flat {ordinal : Nat} {operation : RuntimeOp}
    {fn : Function} (made : ResidentMutation.tagSetterFunction ordinal operation = .ok fn) :
    Flat fn.name := by
  cases operation with
  | setTag tag =>
      unfold ResidentMutation.tagSetterFunction at made
      simp only [RuntimeOp.abiWellFormed, ite_true] at made
      by_cases overflow : tag ≥ UInt32.size
      · simp [overflow] at made
      · simp [overflow, pure, Except.pure] at made
        cases made
        unfold Flat ResidentMutation.tagSetterName
        exact ⟨_, rfl⟩
  | _ =>
      simp only [ResidentMutation.tagSetterFunction] at made
      split at made <;> simp [Bind.bind, Except.bind] at made

private theorem setters_bindings_flat (module : Module) (operation : RuntimeOp)
    (ordinal : Nat) :
    Post (fun binding => Flat (bindingFunction binding).name)
      (do
        let name := ResidentMutation.setterName ordinal
        if module.imports.any (·.declaration? == some name) ||
            module.functions.any (·.name == name) || module.exports.contains name then
          throw (ResidentMutation.LinkError.reservedDeclaration name)
        return Binding.mk operation name
          (← ResidentMutation.setterFunction ordinal operation)) := by
  unfold ResidentMutation.setterName
  post
  rename_i made
  simpa [bindingFunction] using setterFunction_flat made

private theorem tagSetters_bindings_flat (module : Module) (operation : RuntimeOp)
    (ordinal : Nat) :
    Post (fun binding => Flat (bindingFunction binding).name)
      (do
        let name := ResidentMutation.tagSetterName ordinal
        if module.imports.any (·.declaration? == some name) ||
            module.functions.any (·.name == name) || module.exports.contains name then
          throw (ResidentMutation.LinkError.reservedDeclaration name)
        return Binding.mk operation name
          (← ResidentMutation.tagSetterFunction ordinal operation)) := by
  unfold ResidentMutation.tagSetterName
  post
  rename_i made
  simpa [bindingFunction] using tagSetterFunction_flat made

private theorem internalizeBindings_grows (bindings : Array Binding) (module : Module)
    (fresh : ∀ binding ∈ bindings, Flat (bindingFunction binding).name) :
    Post (fun out => Growth module.functions out.functions)
      (internalizeBindings bindings module) := by
  unfold internalizeBindings
  post
  rename_i functions loopOk
  refine Post.loopAt loopOk (fun fs => Growth module.functions fs) ?_ ?_
  · exact Growth.map (Growth.refl module.functions) _ (fun _ => rfl)
  · intro binding member current grows
    let original := binding
    rcases binding with ⟨operation, name, function⟩
    by_cases collides : current.any (·.name == name)
    · simp [collides]
      exact Post.error
    · simp [collides]
      have fnFlat : Flat function.name := by
        simpa [bindingFunction] using fresh original member
      exact Post.ok (Growth.push grows fnFlat)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {result : β} (run : x >>= f = .ok result) :
    ∃ value, x = .ok value ∧ f value = .ok result := by
  cases x with
  | error err => simp [Bind.bind, Except.bind] at run
  | ok value => exact ⟨value, rfl, run⟩

theorem setters : Grows (ResidentMutation.internalizeSetters · false) := by
  intro module
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i memoryOk bindings bindingsMade output outputMade
  have fresh : ∀ binding ∈ bindings, Flat (bindingFunction binding).name := by
    intro binding member
    obtain ⟨pair, pairMember, made⟩ :=
      array_mapM_member bindingsMade member
    rcases pair with ⟨operation, ordinal⟩
    dsimp only at made
    split at made
    · cases made
    · obtain ⟨fn, fnMade, fnEq⟩ := bind_ok made
      cases fnEq
      exact setterFunction_flat fnMade
  exact internalizeBindings_grows bindings module fresh output outputMade

theorem tagSetters : Grows (ResidentMutation.internalizeTagSetters · false) := by
  intro module
  unfold ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i memoryOk bindings bindingsMade output outputMade
  have fresh : ∀ binding ∈ bindings, Flat (bindingFunction binding).name := by
    intro binding member
    obtain ⟨pair, pairMember, made⟩ :=
      array_mapM_member bindingsMade member
    rcases pair with ⟨operation, ordinal⟩
    dsimp only at made
    split at made
    · cases made
    · obtain ⟨fn, fnMade, fnEq⟩ := bind_ok made
      cases fnEq
      exact tagSetterFunction_flat fnMade
  exact internalizeBindings_grows bindings module fresh output outputMade

end FirTalos.Binary.ExternalNames

namespace FirTalos.Binary.ExternalNameMutationIncrement

open private Binding
  incrementOnceFunction rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount
open Fir.Wasm
open Fir.Wasm.Emit
open Lean (Name)
open FirTalos.Binary.HelperExports (Post)

def bindingFunction (binding : Binding) : Function := by
  rcases binding with ⟨operation, name, function⟩
  exact function

private def bindingOperation (binding : Binding) : RuntimeOp := by
  rcases binding with ⟨operation, name, function⟩
  exact operation

private def bindingName (binding : Binding) : Name := by
  rcases binding with ⟨operation, name, function⟩
  exact name

private def start (module : Module) (bindings : Array Binding) : Array Function :=
  let names := bindings.foldl
    (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun names binding => names.insert (bindingOperation binding) (bindingName binding)
  (module.functions.push incrementOnceFunction).map fun function =>
    { function with body := function.body.map (rewriteInstruction names) }

private theorem incrementOnce_flat : FirTalos.Binary.ExternalNames.Flat incrementOnceFunction.name := by
  unfold FirTalos.Binary.ExternalNames.Flat incrementOnceFunction
    Fir.Wasm.Emit.ResidentReferenceCount.incrementOnceName
  exact ⟨"fir_inc_once", rfl⟩

private theorem start_grows (module : Module) (bindings : Array Binding) :
    FirTalos.Binary.ExternalNames.Growth module.functions (start module bindings) := by
  unfold start
  refine FirTalos.Binary.ExternalNames.Growth.map ?_ _ (fun _ => rfl)
  exact FirTalos.Binary.ExternalNames.Growth.push
    (FirTalos.Binary.ExternalNames.Growth.refl module.functions) incrementOnce_flat

theorem loop_grows {module : Module} {bindings : Array Binding} {output : Array Function}
    (fresh : ∀ binding ∈ bindings,
      FirTalos.Binary.ExternalNames.Flat (bindingFunction binding).name)
    (run : forIn bindings (start module bindings) (fun binding functions =>
      if functions.any (·.name == bindingName binding) then
        (throw (ResidentReferenceCount.LinkError.reservedDeclaration (bindingName binding)) :
          Except ResidentReferenceCount.LinkError (ForInStep (Array Function)))
      else (pure (.yield (functions.push (bindingFunction binding))) :
          Except ResidentReferenceCount.LinkError (ForInStep (Array Function)))) = .ok output) :
    FirTalos.Binary.ExternalNames.Growth module.functions output := by
  refine Post.loopAt run (FirTalos.Binary.ExternalNames.Growth module.functions)
    (start_grows module bindings) ?_
  intro binding member functions grows
  let original := binding
  rcases binding with ⟨operation, name, function⟩
  have fnFlat : FirTalos.Binary.ExternalNames.Flat function.name := by
    simpa [bindingFunction] using fresh original member
  split
  · exact Post.error
  · exact Post.ok (by
      change FirTalos.Binary.ExternalNames.Growth module.functions (functions.push function)
      exact FirTalos.Binary.ExternalNames.Growth.push grows fnFlat)

end FirTalos.Binary.ExternalNameMutationIncrement

namespace FirTalos.Binary.ExternalNameMutationRelease

open Fir.Wasm
open Fir.Wasm.Emit
open Lean (Name)
open FirTalos.Binary.HelperExports (Post)
open private decrementWrapper deleteWrapper operationFunction rewriteFunction
  from Fir.Wasm.Emit.ResidentRelease

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {result : β} (run : x >>= f = .ok result) :
    ∃ value, x = .ok value ∧ f value = .ok result := by
  cases x with
  | error err => simp [Bind.bind, Except.bind] at run
  | ok value => exact ⟨value, rfl, run⟩

private theorem releaseName_flat (ordinal : Nat) :
    FirTalos.Binary.ExternalNames.Flat (ResidentRelease.releaseName ordinal) := by
  unfold FirTalos.Binary.ExternalNames.Flat ResidentRelease.releaseName
  exact ⟨_, rfl⟩

private theorem releaseHeader_flat :
    FirTalos.Binary.ExternalNames.Flat ResidentRelease.releaseHeaderName := by
  unfold FirTalos.Binary.ExternalNames.Flat ResidentRelease.releaseHeaderName
  exact ⟨"fir_release_header", rfl⟩

private theorem decrementOnce_flat :
    FirTalos.Binary.ExternalNames.Flat ResidentRelease.decrementOnceName := by
  unfold FirTalos.Binary.ExternalNames.Flat ResidentRelease.decrementOnceName
  exact ⟨"fir_dec_once", rfl⟩

private theorem operationFunction_flat {ordinal : Nat} {operation : RuntimeOp}
    {recycle : Bool} {function : Function}
    (made : operationFunction ordinal operation recycle = .ok function) :
    FirTalos.Binary.ExternalNames.Flat function.name := by
  cases operation with
  | dec amount check known =>
      unfold operationFunction at made
      unfold decrementWrapper at made
      obtain ⟨word, wordMade, made⟩ := bind_ok made
      simp only [pure, Except.pure] at made
      cases made
      exact releaseName_flat ordinal
  | delete =>
      unfold operationFunction at made
      simp only [pure, Except.pure] at made
      cases made
      exact releaseName_flat ordinal
  | _ => simp [operationFunction] at made

open Fir.Wasm
open Fir.Wasm.Emit
open private rewriteFunction from Fir.Wasm.Emit.ResidentRelease

theorem grows : FirTalos.Binary.ExternalNames.Grows
    (Fir.Wasm.Emit.ResidentRelease.internalizeReleases · false) := by
  intro module output run
  obtain ⟨operations, onceFunction, recycle, wrappers, onceMade, wrappersMade, shape⟩ :=
    FirTalos.Binary.HelperStays.releases_form run
  have originalToSpecialized :
      FirTalos.Binary.ExternalNames.Growth module.functions
        (Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrements module).functions := by
    unfold Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrements
    exact FirTalos.Binary.ExternalNames.Growth.map
      (FirTalos.Binary.ExternalNames.Growth.refl module.functions) _ (fun _ => rfl)
  let rewritten := (Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrements module).functions.map
    (rewriteFunction (operations.toList.zipIdx.map
      fun pair => (pair.1, ResidentRelease.releaseName pair.2)))
  have rewrittenGrowth : FirTalos.Binary.ExternalNames.Growth module.functions rewritten := by
    exact FirTalos.Binary.ExternalNames.Growth.trans originalToSpecialized
      (FirTalos.Binary.ExternalNames.Growth.map
        (FirTalos.Binary.ExternalNames.Growth.refl
          (Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrements module).functions)
        _ (fun _ => rfl))
  have onceFlat : FirTalos.Binary.ExternalNames.Flat onceFunction.name := by
    rw [FirTalos.Binary.HelperStays.once_name onceMade]
    exact decrementOnce_flat
  have headerAndOnce : ∀ function ∈ #[ResidentRelease.releaseHeaderFunction, onceFunction],
      FirTalos.Binary.ExternalNames.Flat function.name := by
    intro function member
    have memberList : function ∈ [ResidentRelease.releaseHeaderFunction, onceFunction] :=
      Array.mem_toList_iff.mpr member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memberList
    rcases memberList with headerEq | onceEq
    · subst function
      exact releaseHeader_flat
    · subst function
      exact onceFlat
  have wrappersFlat : ∀ function ∈ wrappers.toArray,
      FirTalos.Binary.ExternalNames.Flat function.name := by
    intro function member
    have memberList : function ∈ wrappers := by simpa using member
    obtain ⟨pair, pairMember, made⟩ :=
      FirTalos.Binary.ExternalNames.list_mapM_member wrappersMade memberList
    rcases pair with ⟨operation, ordinal⟩
    exact operationFunction_flat made
  rw [shape]
  exact FirTalos.Binary.ExternalNames.Growth.append
    (FirTalos.Binary.ExternalNames.Growth.append rewrittenGrowth headerAndOnce) wrappersFlat

end FirTalos.Binary.ExternalNameMutationRelease

namespace FirTalos.Binary.ExternalNames

theorem increments : Grows (Fir.Wasm.Emit.ResidentReferenceCount.internalizeIncrements · false) := by
  intro module
  unfold Fir.Wasm.Emit.ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i memoryOk available bindings bindingsMade output loopMade
  have fresh : ∀ binding ∈ bindings,
      Flat (FirTalos.Binary.ExternalNameMutationIncrement.bindingFunction binding).name := by
    intro binding member
    obtain ⟨pair, pairMember, made⟩ :=
      array_mapM_member bindingsMade member
    rcases pair with ⟨operation, ordinal⟩
    dsimp only at made
    split at made
    · cases made
    · cases operation with
      | inc amount check =>
          obtain ⟨function, fnMade, fnEq⟩ := bind_ok made
          cases fnEq
          cases fnMade
          unfold FirTalos.Binary.ExternalNames.Flat
            Fir.Wasm.Emit.ResidentReferenceCount.incrementName
          exact ⟨_, rfl⟩
      | _ => simp [Bind.bind, Except.bind] at made
  exact FirTalos.Binary.ExternalNameMutationIncrement.loop_grows fresh loopMade

theorem releases : Grows (Fir.Wasm.Emit.ResidentRelease.internalizeReleases · false) :=
  FirTalos.Binary.ExternalNameMutationRelease.grows

end FirTalos.Binary.ExternalNames
