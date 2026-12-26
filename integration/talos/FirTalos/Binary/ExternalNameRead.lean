import FirTalos.Binary.ExternalNameGrowth
import FirTalos.Binary.ExternalNameCallSite

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open HelperExports (Post)
open private internalizeOperationUnchecked internalizeOperation
  internalizeOperationWithCallSiteRewrites rewriteRuntimeFunction validateInput validateOutput
  getObjTagNatFunction objectProjectionFunction scalarProjectionFunction
  closureProjectionFunction ClosureApplicationGlobals installClosureApplicationGlobals isClosureApplicationOperation
  closureMatchFunction takeClosureApplicationFunction closureDescriptorApplicationBody
  checkedClosureWord takeClosureApplicationName
  checkedProjectionOffset readProjectionFunction
  internalizeOperationsUnchecked rewriteRuntimeInstructionBatch RuntimeBinding RuntimeBinding.mk RuntimeBinding.name RuntimeBinding.function
  from Fir.Wasm.Emit.ResidentRuntime

private theorem operationUnchecked_grows (operation : RuntimeOp) (name : Name)
    (function : Function) (flat : Flat function.name) :
    Grows (fun m => internalizeOperationUnchecked operation name function m) := by
  intro m
  unfold internalizeOperationUnchecked
  post
  all_goals
    first
    | exact (Growth.refl _).map _ (by intro; rfl)
    | exact ((Growth.refl _).map _ (by intro; rfl)).push flat


private theorem bind_ok {ε α β : Type} {left : Except ε α} {next : α → Except ε β}
    {out : β} (ok : left >>= next = .ok out) :
    ∃ value, left = .ok value ∧ next value = .ok out := by
  cases left with
  | error e => simp [Bind.bind, Except.bind] at ok
  | ok value => exact ⟨value, rfl, by simpa [Bind.bind, Except.bind] using ok⟩

private theorem internalizeOperation_grows (operation : RuntimeOp) (name : Name)
    (function : Function) (flat : Flat function.name) :
    Grows (fun m => internalizeOperation operation name function m false) := by
  intro m out run
  unfold internalizeOperation at run
  simp only [validateInput, validateOutput, Bool.false_eq_true, ite_false,
    Bind.bind, Except.bind, pure, Except.pure] at run
  cases hInner : internalizeOperationUnchecked operation name function m with
  | error err => simp [hInner] at run
  | ok innerOut =>
      simp [hInner] at run
      cases run
      exact operationUnchecked_grows operation name function flat m out hInner

private theorem internalizeOperationWithCallSiteRewrites_grows
    (rewrites : Array ResidentCallSite.Rewrite) (operation : RuntimeOp) (name : Name)
    (function : Function) (flat : Flat function.name) :
    Grows (fun m => internalizeOperationWithCallSiteRewrites rewrites operation name function m false) := by
  intro m out run
  unfold internalizeOperationWithCallSiteRewrites at run
  simp only [validateInput, validateOutput, Bool.false_eq_true, ite_false,
    Bind.bind, Except.bind, pure, Except.pure] at run
  cases hRewrite : ResidentCallSite.rewriteModuleFunctions rewrites m with
  | error err => simp [hRewrite] at run
  | ok fs =>
      let next : Module := { m with functions := fs, runtimeOperations := Fir.Wasm.collectRuntimeOps fs }
      cases hInner : internalizeOperationUnchecked operation name function next with
      | error err => simp [hRewrite, next, hInner] at run
      | ok innerOut =>
          simp [hRewrite, next, hInner] at run
          cases run
          have source := callSiteRewrite_grows hRewrite
          have target := operationUnchecked_grows operation name function flat next out hInner
          exact source.trans target



private theorem objectProjectionFunction_flat {index : Nat} {result : AbiKind} {function : Function}
    (ok : objectProjectionFunction index result = .ok function) : Flat function.name := by
  cases nameEq : ResidentRuntime.readProjectionName? (.objectProj index result) with
  | none => simp [objectProjectionFunction, nameEq] at ok
  | some name =>
      cases offsetEq : checkedProjectionOffset (Concrete.headerBytes + Concrete.target.semanticSlotBytes * index) with
      | error err =>
          have hOffset : checkedProjectionOffset (Concrete.headerBytes + 4 * index) = .error err := by
            simpa [Concrete.target] using offsetEq
          rcases (by simpa [objectProjectionFunction, nameEq] using ok) with ⟨offset, hOk, _⟩
          rw [hOffset] at hOk
          cases hOk
      | ok offset =>
          rcases (by simpa [objectProjectionFunction, nameEq] using ok) with ⟨fieldOffset, _, functionEq⟩
          rw [functionEq]
          exact flat_of_helper (HelperExports.read_helper nameEq)

private theorem scalarProjectionFunction_flat {width byteOffset : Nat} {result : AbiKind}
    {function : Function}
    (ok : scalarProjectionFunction width byteOffset result = .ok function) : Flat function.name := by
  cases nameEq : ResidentRuntime.readProjectionName? (.scalarProj width byteOffset result) with
  | none => simp [scalarProjectionFunction, nameEq] at ok
  | some name =>
      cases offsetEq : checkedProjectionOffset (Concrete.headerBytes + Concrete.target.semanticSlotBytes * width + byteOffset) with
      | error err =>
          have hOffset : checkedProjectionOffset (Concrete.headerBytes + 4 * width + byteOffset) = .error err := by
            simpa [Concrete.target] using offsetEq
          rcases (by simpa [scalarProjectionFunction, nameEq] using ok) with ⟨offset, hOk, _⟩
          rw [hOffset] at hOk
          cases hOk
      | ok offset =>
          rcases (by simpa [scalarProjectionFunction, nameEq] using ok) with ⟨fieldOffset, _, functionEq⟩
          rw [functionEq]
          exact flat_of_helper (HelperExports.read_helper nameEq)

private theorem readProjectionFunction_flat {operation : RuntimeOp} {function : Function}
    (ok : readProjectionFunction operation = .ok function) : Flat function.name := by
  unfold readProjectionFunction at ok
  cases operation with
  | objectProj index result => exact objectProjectionFunction_flat ok
  | scalarProj width byteOffset result => exact scalarProjectionFunction_flat ok
  | _ => simp at ok


private theorem closureProjectionFunction_flat {globals : ClosureApplicationGlobals}
    {index : Nat} {result : AbiKind} {recycle : Bool} {function : Function}
    (ok : closureProjectionFunction globals true index result recycle = .ok function) :
    Flat function.name := by
  let probe : RuntimeOp := .closureProj `resident (index + 2) (index + 1) index result
  cases nameEq : ResidentRuntime.closureProjectionName? probe with
  | none => simp [closureProjectionFunction, probe, nameEq] at ok
  | some name =>
      cases offsetEq : checkedProjectionOffset (Concrete.headerBytes + Concrete.captureSlotBytes * index) with
      | error err =>
          have hOffset : checkedProjectionOffset (Concrete.headerBytes + 8 * index) = .error err := by
            simpa [Concrete.captureSlotBytes] using offsetEq
          rcases (by simpa [closureProjectionFunction, probe, nameEq] using ok) with ⟨offset, hOk, _⟩
          rw [hOffset] at hOk
          cases hOk
      | ok offset =>
          rcases (by simpa [closureProjectionFunction, probe, nameEq] using ok) with ⟨fieldOffset, _, functionEq⟩
          rw [functionEq]
          exact flat_of_helper (HelperExports.closure_helper nameEq)


private theorem takeClosureApplicationFunction_flat {descriptors : Array (Array AbiKind)}
    {globals : ClosureApplicationGlobals} {recycle : Bool} {function : Function}
    (ok : takeClosureApplicationFunction descriptors globals recycle = .ok function) :
    Flat function.name := by
  unfold takeClosureApplicationFunction at ok
  cases bodyRun : closureDescriptorApplicationBody descriptors globals 0 recycle with
  | error err => simp [bodyRun] at ok
  | ok body =>
      simp [bodyRun] at ok
      have functionName : function.name = takeClosureApplicationName := by
        rw [← ok]
      rw [functionName]
      unfold takeClosureApplicationName
      exact ⟨"fir_take_closure_application", rfl⟩

private theorem closureMatchFunction_flat {dispatch : Array Name} {operation : RuntimeOp}
    {function : Function}
    (ok : closureMatchFunction dispatch true operation = .ok function) : Flat function.name := by
  unfold closureMatchFunction at ok
  cases coordinateEq : ResidentRuntime.closureMatchCoordinate? dispatch operation with
  | none =>
      rw [coordinateEq] at ok
      cases target : operation.closureTarget? <;> simp [target] at ok
  | some coordinate =>
      rw [coordinateEq] at ok
      rcases coordinate with ⟨targetId, arity, fixed⟩
      cases nameEq : ResidentRuntime.closureMatchName? dispatch operation with
      | none =>
          rw [nameEq] at ok
          cases operation.closureTarget? <;> simp at ok
      | some name =>
          rw [nameEq] at ok
          cases targetRun : checkedClosureWord targetId with
          | error err =>
              simp only [Bind.bind, Except.bind, targetRun] at ok
              cases ok
          | ok target =>
              simp only [Bind.bind, Except.bind, targetRun] at ok
              cases arityRun : checkedClosureWord arity with
              | error err =>
                  simp [arityRun] at ok
              | ok arityWord =>
                  simp [arityRun] at ok
                  cases fixedRun : checkedClosureWord fixed with
                  | error err =>
                      simp [fixedRun] at ok
                  | ok fixedWord =>
                      simp [fixedRun] at ok
                      have functionName : function.name = name := by
                        injection ok with functionEq
                        rw [← functionEq]
                      rw [functionName]
                      exact flat_of_helper (HelperExports.match_helper nameEq)


private abbrev BindingState := Array Function × Std.HashMap Name Function × Array Function

private def internalizeBindingStep (binding : RuntimeBinding) (state : BindingState) :
    Except ResidentRuntime.LinkError (ForInStep BindingState) := do
  let functions := state.1
  let functionsByName := state.2.1
  let addedFunctions := state.2.2
  match functionsByName.get? (RuntimeBinding.name binding) with
  | none =>
      pure (.yield (functions.push (RuntimeBinding.function binding),
        functionsByName.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
        addedFunctions.push (RuntimeBinding.function binding)))
  | some existing =>
      if existing == RuntimeBinding.function binding then
        pure (.yield state)
      else
        throw (.reservedDeclaration (RuntimeBinding.name binding))

private theorem internalizeBindingStep_post {bindings : Array RuntimeBinding} {m : Module}
    (flat : ∀ b ∈ bindings, Flat (RuntimeBinding.function b).name)
    (binding : RuntimeBinding) (member : binding ∈ bindings) (state : BindingState)
    (growth : Growth m.functions state.1) :
    Post (fun result => Growth m.functions result.value.1) (internalizeBindingStep binding state) := by
  unfold internalizeBindingStep
  cases found : state.2.1.get? (RuntimeBinding.name binding) with
  | none =>
      simp only [found, pure, Except.pure]
      exact Post.pure (by simpa using growth.push (flat binding member))
  | some existing =>
      by_cases same : existing == RuntimeBinding.function binding
      · simp only [found, same, pure, Except.pure]
        exact Post.pure growth
      · simp only [found, same, pure, Except.pure]
        exact Post.throw

private theorem internalizeBindingLoop_grows {bindings : Array RuntimeBinding} {m : Module}
    (flat : ∀ b ∈ bindings, Flat (RuntimeBinding.function b).name)
    (initial : BindingState) (start : Growth m.functions initial.1)
    {state : BindingState}
    (run : forIn bindings initial internalizeBindingStep = .ok state) :
    Growth m.functions state.1 := by
  exact Post.loopAt run (fun state => Growth m.functions state.1) start
    (fun binding member state growth =>
      internalizeBindingStep_post flat binding member state growth)

private def bindingStart (bindings : Array RuntimeBinding) (m : Module) : BindingState :=
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun names binding =>
    names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding)
  let functions := m.functions.map fun function =>
    { function with body := function.body.map (rewriteRuntimeInstructionBatch names) }
  let functionsByName := functions.foldl
    (init := Std.HashMap.emptyWithCapacity (functions.size + bindings.size))
    fun byName function => byName.insert function.name function
  (functions, functionsByName, #[])

private theorem bindingStart_growth (bindings : Array RuntimeBinding) (m : Module) :
    Growth m.functions (bindingStart bindings m).1 := by
  unfold bindingStart
  exact (Growth.refl _).map _ (fun _ => rfl)

private theorem batch_grows (bindings : Array RuntimeBinding)
    (flat : ∀ b ∈ bindings, Flat (RuntimeBinding.function b).name) :
    Grows (fun m => internalizeOperationsUnchecked bindings m) := by
  intro m
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (Growth.refl _)) (fun _ => ?_)
  post
  all_goals
    rename_i exportsRun
    rename_i notEmptyOk checkedUnit importedCheck memoryOption memoryNone functionState functionLoop exportsState
    have functionGrowth : Growth m.functions functionState.1 := by
      exact internalizeBindingLoop_grows flat (bindingStart bindings m)
        (bindingStart_growth bindings m) functionLoop
    refine Post.loopAt exportsRun (fun _ => Growth m.functions functionState.1) functionGrowth ?_
    intro binding member state old
    post
    all_goals exact old

theorem readProjections : Grows (ResidentRuntime.internalizeReadProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeReadProjections
  post
  rename_i inputUnit inputOk bindings hBindings result hBatch
  have allFlat : ∀ b ∈ bindings, Flat (RuntimeBinding.function b).name := by
    intro b member
    obtain ⟨operation, operationMember, row⟩ := array_mapM_member hBindings member
    cases nameEq : ResidentRuntime.readProjectionName? operation with
    | none => simp [nameEq] at row
    | some name =>
        cases fRun : readProjectionFunction operation with
        | error err => simp [nameEq, fRun] at row
        | ok function =>
            simp only [nameEq, fRun, Bind.bind, Except.bind, pure, Except.pure] at row
            injection row with bindingEq
            have functionEq : function.name = (RuntimeBinding.function b).name := by
              have fields := congrArg (fun value => (RuntimeBinding.function value).name) bindingEq
              simpa using fields
            rw [← functionEq]
            exact readProjectionFunction_flat fRun
  change Post (fun (output : Module) => Growth m.functions output.functions) (.ok result)
  exact Post.ok (P := fun (output : Module) => Growth m.functions output.functions)
    (batch_grows bindings allFlat m result hBatch)

theorem closureProjections : Grows (ResidentRuntime.internalizeClosureProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureProjections
  post
  rename_i inputUnit inputOk bindings hBindings result hBatch
  let base := if m.runtimeOperations.any isClosureApplicationOperation = true then
      (installClosureApplicationGlobals m).1 else m
  have baseGrowth : Growth m.functions base.functions := by
    by_cases hasApplication : m.runtimeOperations.any isClosureApplicationOperation = true
    · simp [base, hasApplication, installClosureApplicationGlobals]
      exact Growth.refl _
    · simp [base, hasApplication]
      exact Growth.refl _
  have allFlat : ∀ b ∈ bindings, Flat (RuntimeBinding.function b).name := by
    intro b member
    obtain ⟨operation, operationMember, row⟩ := array_mapM_member hBindings member
    cases nameEq : ResidentRuntime.closureProjectionName? operation with
    | none => simp [nameEq] at row
    | some name =>
        cases coordinateEq : ResidentRuntime.closureProjectionCoordinate? operation with
        | none => simp [nameEq, coordinateEq] at row
        | some coordinate =>
            obtain ⟨function, functionRun, returned⟩ := bind_ok (by
              simpa only [nameEq, coordinateEq] using row)
            have functionEq : function.name = (RuntimeBinding.function b).name := by
              injection returned with bindingEq
              have fields := congrArg (fun value => (RuntimeBinding.function value).name) bindingEq
              simpa using fields
            rw [← functionEq]
            exact closureProjectionFunction_flat functionRun
  change Post (fun (output : Module) => Growth m.functions output.functions) (.ok result)
  have batchRun : internalizeOperationsUnchecked bindings base = .ok result := by
    by_cases hasApplication : m.runtimeOperations.any isClosureApplicationOperation = true
    · simpa [base, hasApplication] using hBatch
    · simpa [base, hasApplication] using hBatch
  exact Post.ok (P := fun (output : Module) => Growth m.functions output.functions)
    (baseGrowth.trans (batch_grows bindings allFlat base result batchRun))

theorem closureMatches : Grows (ResidentRuntime.internalizeClosureMatches · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureMatches
  post
  all_goals first
    | exact Growth.refl _
    | rename_i inputUnit inputOk globals globalsRun reserved takeFunction takeRun bindings hBindings result hBatch
      let base : Module := { m with functions := m.functions.push takeFunction }
      have takeFlat : Flat takeFunction.name := takeClosureApplicationFunction_flat takeRun
      have baseGrowth : Growth m.functions base.functions := by
        simp [base]
        exact (Growth.refl _).push takeFlat
      have allFlat : ∀ b ∈ bindings, Flat (RuntimeBinding.function b).name := by
        intro b member
        obtain ⟨operation, operationMember, row⟩ := array_mapM_member hBindings member
        cases nameEq : ResidentRuntime.closureMatchName? base.closureDispatch operation with
        | none =>
            rw [nameEq] at row
            cases target : operation.closureTarget? <;> simp [target] at row
        | some name =>
            rw [nameEq] at row
            obtain ⟨function, functionRun, returned⟩ := bind_ok row
            simp only [pure, Except.pure] at returned
            have functionEq : function.name = (RuntimeBinding.function b).name := by
              injection returned with bindingEq
              have fields := congrArg (fun value => (RuntimeBinding.function value).name) bindingEq
              simpa using fields
            rw [← functionEq]
            exact closureMatchFunction_flat functionRun
      have batchRun : internalizeOperationsUnchecked bindings base = .ok result := by
        simpa [base] using hBatch
      change Post (fun (output : Module) => Growth m.functions output.functions) (.ok result)
      exact Post.ok (P := fun (output : Module) => Growth m.functions output.functions)
        (baseGrowth.trans (batch_grows bindings allFlat base result batchRun))

theorem getTag : Grows (ResidentRuntime.internalizeGetTag · false) := by
  unfold ResidentRuntime.internalizeGetTag
  have flat : Flat ResidentRuntime.getTagFunction.name := by
    unfold ResidentRuntime.getTagFunction ResidentRuntime.getTagName
    exact ⟨"fir_getTag", rfl⟩
  exact internalizeOperationWithCallSiteRewrites_grows ResidentRuntime.callSiteRewrites
    .getTag ResidentRuntime.getTagName ResidentRuntime.getTagFunction flat

theorem isShared : Grows (ResidentRuntime.internalizeIsShared · false) := by
  unfold ResidentRuntime.internalizeIsShared
  have flat : Flat ResidentRuntime.isSharedFunction.name := by
    unfold ResidentRuntime.isSharedFunction ResidentRuntime.isSharedName
    exact ⟨"fir_isShared", rfl⟩
  exact internalizeOperation_grows .isShared ResidentRuntime.isSharedName
    ResidentRuntime.isSharedFunction flat

private theorem getObjTagNatFlat : Flat getObjTagNatFunction.name := by
  unfold getObjTagNatFunction ResidentRuntime.getObjTagNatDeclaration
  exact ⟨"getObjTagNat", rfl⟩

theorem getObjTagNatAvailable : Grows (ResidentRuntime.internalizeGetObjTagNat · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetObjTagNat
  post
  all_goals first
    | exact Growth.refl _
    | exact Post.pure ((Growth.refl _).push getObjTagNatFlat)

end FirTalos.Binary.ExternalNames
