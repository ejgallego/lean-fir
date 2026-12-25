import FirTalos.ExportRoutingRefinementRoute
import Fir.Wasm.Emit.TailCall
import Batteries.Tactic.OpenPrivate

/-!
# Interchanging export routing and tail-call elimination

The compiler routes exports after eliminating self calls. For the simulation,
we need to run routing first. A successful route on the rewritten module
can be replayed on its input, even with repeated requests, imported constants
or unknown names. It suffices that each initializer and any fresh copy of it
are unchanged by the self-call rewrite.
-/

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.TailCall
open private routeOne singletonResult? freshEvaluator from Fir.Wasm.Emit.CachedExport
open private freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open private one_internal from FirTalos.ExportRoutingRefinementRoute
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall

/-- The module component of the enabled tail-call pass. -/
def tailModule (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with functions := m.functions.map fun f => (rewriteFunction f).1 }

private theorem map_getElem! {α β : Type} [Inhabited α] [Inhabited β] (xs : Array α)
    (f : α → β) (i : Nat) (bound : i < xs.size) :
    (xs.map f)[i]! = f xs[i]! := by
  have mapped := Array.getElem?_eq_some_getElem! (xs.map f) i (by simpa using bound)
  rw [Array.getElem?_map] at mapped
  have original := Array.getElem?_eq_some_getElem! xs i bound
  rw [original] at mapped
  exact Option.some.inj mapped.symm

@[simp] theorem tailModule_imports (m : Fir.Wasm.Module) :
    (tailModule m).imports = m.imports := rfl

@[simp] theorem tailModule_initializers (m : Fir.Wasm.Module) :
    (tailModule m).initializers = m.initializers := rfl

@[simp] theorem tailModule_runtimeOperations (m : Fir.Wasm.Module) :
    (tailModule m).runtimeOperations = m.runtimeOperations := rfl

@[simp] theorem tailModule_functionNames (m : Fir.Wasm.Module) :
    (tailModule m).functions.map (·.name) = m.functions.map (·.name) := by
  exact rewriteFunctions_preservesNames m.functions

@[simp] theorem tailModule_functionSize (m : Fir.Wasm.Module) :
    (tailModule m).functions.size = m.functions.size := by
  simp [tailModule]

private theorem tailModule_functionAt (m : Fir.Wasm.Module) (i : Nat)
    (bound : i < m.functions.size) :
    (tailModule m).functions[i]! = (rewriteFunction m.functions[i]!).1 := by
  simp only [tailModule]
  exact map_getElem! m.functions (fun f => (rewriteFunction f).1) i bound

theorem tailModule_findIdx (m : Fir.Wasm.Module) (name : Name) :
    (tailModule m).functions.findIdx? (·.name == name) =
      m.functions.findIdx? (·.name == name) := by
  simp only [tailModule, Array.findIdx?_map]
  congr 1
  funext function
  simp [(rewriteFunction_preservesHeader function).1]

private theorem findIdx_name_of_mem {m : Fir.Wasm.Module} {name : Name}
    (member : RouteNamesHaveRows m [name]) :
    ∃ i, m.functions.findIdx? (·.name == name) = some i := by
  obtain ⟨function, functionMem, functionName⟩ := member name (by simp)
  cases found : m.functions.findIdx? (·.name == name) with
  | none =>
      have missing := Array.findIdx?_eq_none_iff.mp found function functionMem
      simp [functionName] at missing
  | some i => exact ⟨i, rfl⟩

private theorem routeOne_success {module : Fir.Wasm.Module} {name : Name}
    {slot i : Nat} {kind : AbiKind}
    (init : module.initializers.findIdx? (· == name) = some slot)
    (found : module.functions.findIdx? (·.name == name) = some i)
    (results : module.functions[i]!.results = #[kind])
    (operation : .cacheSet name kind ∈ module.runtimeOperations) :
    ∃ out, routeOne module name = .ok out := by
  cases routed : routeOne module name with
  | ok out => exact ⟨out, rfl⟩
  | error error =>
      have failed : (routeOne module name).toOption = none := by rw [routed]; rfl
      simp [routeOne, init, found, results, operation, singletonResult?] at failed
      split at failed
      · split at failed <;> simp_all [Except.toOption, pure, Except.pure]
      · simp_all [Except.toOption, pure, Except.pure]

private theorem replace_findIdx_name {n : Fir.Wasm.Module} {i j : Nat}
    {s : Slot} {name : Name}
    (found : n.functions.findIdx? (·.name == name) = some j) :
    (replace n i s).functions.findIdx? (·.name == name) = some j := by
  obtain ⟨bound, yes, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have extended := replace_extends n i s
  have newBound : j < (replace n i s).functions.size := by
    simp [replace_size]
    omega
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨newBound, ?_, ?_⟩
  · rw [← atBang newBound, extended.names j bound, atBang bound]
    exact yes
  · intro k hk
    have oldBound : k < n.functions.size := Nat.lt_trans hk bound
    have newKBound : k < (replace n i s).functions.size := Nat.lt_trans hk newBound
    rw [← atBang newKBound, extended.names k oldBound, atBang oldBound]
    exact before k hk

private def cacheGuard (function : Fir.Wasm.Function) (name : Name)
    (slot : Nat) (kind : AbiKind) (evalName : Name) : Fir.Wasm.Function :=
  { function with locals := #[], body := loadBody name slot kind evalName }

private theorem rewriteCacheGuard (function : Fir.Wasm.Function) (name : Name)
    (slot : Nat) (kind : AbiKind) (evalName : Name) :
    (rewriteFunction (cacheGuard function name slot kind evalName)).1 =
      cacheGuard function name slot kind evalName := by
  have noSelf :
      containsDirectSelfTailCall (cacheGuard function name slot kind evalName)
        (cacheGuard function name slot kind evalName).body = false := by
    simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
      cacheGuard, loadBody]
  simp [rewriteFunction, noSelf]

private structure RouteStable (base current : Fir.Wasm.Module) : Prop where
  extension : Extends base current
  initializers : current.initializers = base.initializers
  operations : current.runtimeOperations = base.runtimeOperations
  imported : ∀ name k,
    findImportTarget? base (.declaration name) = some k →
    base.functions.findIdx? (·.name == name) = none →
    current.functions.findIdx? (·.name == name) = none
  rows : ∀ name, name ∈ base.initializers →
    ∀ slot, base.initializers.findIdx? (· == name) = some slot →
      ∀ i, base.functions.findIdx? (·.name == name) = some i →
        (current.functions[i]! = base.functions[i]! ∨
          ∃ kind evalName,
            current.functions[i]! = cacheGuard base.functions[i]! name slot kind evalName ∧
            base.functions[i]!.results = #[kind])

private theorem RouteStable.empty {base : Fir.Wasm.Module} : RouteStable base base := by
  refine ⟨Extends.refl base, rfl, rfl, ?_, ?_⟩
  · intro name k _ no
    exact no
  · intro name _init slot _slotFound i _baseFound
    exact Or.inl rfl

private theorem importedName_mem {module : Fir.Wasm.Module} {name : Name} {i : Nat}
    (found : findImportTarget? module (.declaration name) = some i) :
    name ∈ module.imports.filterMap (·.declaration?) := by
  have found' : module.imports.findIdx? (fun sourceImport =>
      sourceImport.declaration? == some name) = some i := by
    simpa [findImportTarget?] using found
  have selected := Array.findIdx?_eq_some_iff_getElem.mp found'
  obtain ⟨bound, is, _⟩ := selected
  have declarationEq : module.imports[i].declaration? = some name :=
    beq_iff_eq.mp is
  apply Array.mem_filterMap.mpr
  exact ⟨module.imports[i], Array.getElem_mem bound, declarationEq⟩

private theorem RouteStable.afterReplace {base current : Fir.Wasm.Module}
    (stable : RouteStable base current)
    {name : Name}
    {slot i : Nat} (slotFound : base.initializers.findIdx? (· == name) = some slot)
    (currentFound : current.functions.findIdx? (·.name == name) = some i)
    (kind : AbiKind)
    (selectedResults : base.functions[i]!.results = #[kind]) :
    RouteStable base (replace current i ⟨name, kind, slot, 0, current.functions.size⟩) := by
  have extended := replace_extends current i
    ⟨name, kind, slot, 0, current.functions.size⟩
  refine ⟨stable.extension.trans extended, ?_, ?_, ?_, ?_⟩
  · change current.initializers = base.initializers
    exact stable.initializers
  · change current.runtimeOperations = base.runtimeOperations
    exact stable.operations
  · intro target targetIndex baseImport noBase
    have noCurrent := stable.imported target targetIndex baseImport noBase
    apply Array.findIdx?_eq_none_iff.mpr
    intro function functionMember
    apply Bool.eq_false_iff.mpr
    intro nameEq
    have outputName : target ∈
        (replace current i ⟨name, kind, slot, 0, current.functions.size⟩).functions.map (·.name) :=
      Array.mem_map.mpr ⟨function, functionMember, beq_iff_eq.mp nameEq⟩
    rw [replace_names, Array.mem_push] at outputName
    rcases outputName with oldName | rfl
    · obtain ⟨old, oldMember, oldEq⟩ := Array.mem_map.mp oldName
      have miss := Array.findIdx?_eq_none_iff.mp noCurrent old oldMember
      simp [oldEq] at miss
    · have fresh := freshEvaluator_not_used current name
      apply fresh
      rw [Array.mem_append]
      have currentImport :
          findImportTarget? current (.declaration (freshEvaluator current name)) = some targetIndex := by
        simpa [findImportTarget?, stable.extension.imports] using baseImport
      exact Or.inr (importedName_mem currentImport)
  · intro target targetInit targetSlot targetSlotFound j baseLookup
    have currentLookup := stable.extension.index baseLookup
    have rowShape := stable.rows target targetInit targetSlot targetSlotFound j baseLookup
    by_cases sameTarget : target = name
    · subst target
      have sameIndex : j = i := by
        exact Option.some.inj (currentLookup.symm.trans currentFound)
      have sameSlot : targetSlot = slot := by
        exact Option.some.inj (targetSlotFound.symm.trans slotFound)
      subst targetSlot
      subst j
      right
      refine ⟨kind, freshEvaluator current name, ?_, ?_⟩
      have baseBound := (selected baseLookup).1
      have rowName : current.functions[i]!.name = base.functions[i]!.name :=
        stable.extension.names i baseBound
      have rowParams : current.functions[i]!.params = base.functions[i]!.params :=
        stable.extension.params i baseBound
      have rowResults : current.functions[i]!.results = base.functions[i]!.results :=
        stable.extension.results i baseBound
      rw [replace_new (n := current) (i := i)
        (s := ⟨name, kind, slot, 0, current.functions.size⟩) (selected currentFound).1]
      simp [cacheGuard, rowName, rowParams, rowResults]
      exact selectedResults
    · have diffIndex : j ≠ i := by
        intro eq
        subst j
        have targetName : current.functions[i]!.name = target :=
          beq_iff_eq.mp (selected currentLookup).2.1
        have requestName : current.functions[i]!.name = name :=
          beq_iff_eq.mp (selected currentFound).2.1
        exact sameTarget (targetName.symm.trans requestName)
      rcases rowShape with original | ⟨oldKind, evalName, oldGuard, oldResult⟩
      · left
        rw [replace_old (s := ⟨name, kind, slot, 0, current.functions.size⟩)
          (selected currentLookup).1 diffIndex]
        exact original
      · right
        refine ⟨oldKind, evalName, ?_, ?_⟩
        rw [replace_old (s := ⟨name, kind, slot, 0, current.functions.size⟩)
          (selected currentLookup).1 diffIndex]
        · exact oldGuard
        · exact oldResult

private theorem RouteStable.rowTailStable {base current : Fir.Wasm.Module}
    {name : Name} (initMember : name ∈ base.initializers)
    {slot i : Nat}
    (baseFound : base.functions.findIdx? (·.name == name) = some i)
    (currentFound : current.functions.findIdx? (·.name == name) = some i)
    (rowShape : current.functions[i]! = base.functions[i]! ∨
      ∃ kind evalName,
        current.functions[i]! = cacheGuard base.functions[i]! name slot kind evalName ∧
        base.functions[i]!.results = #[kind])
    (rewriteStable : ∀ f ∈ base.functions, f.name ∈ base.initializers → ∀ y,
      y = f.name ∨ y ∉
        (base.functions.map (·.name) ++ base.imports.filterMap (·.declaration?)) →
      (rewriteFunction {f with name := y}).1 = {f with name := y}) :
    (tailModule current).functions[i]! = current.functions[i]! := by
  have baseBound := (selected baseFound).1
  have currentBound := (selected currentFound).1
  have baseName : base.functions[i]!.name = name := beq_iff_eq.mp (selected baseFound).2.1
  have baseMember : base.functions[i]! ∈ base.functions := by
    have ordinary := Array.getElem?_eq_some_getElem base.functions i baseBound
    have bang := Array.getElem?_eq_some_getElem! base.functions i baseBound
    exact Array.mem_iff_getElem.mpr ⟨i, baseBound,
      Option.some.inj (ordinary.symm.trans bang)⟩
  have rowNameInit : base.functions[i]!.name ∈ base.initializers := by
    rw [baseName]
    exact initMember
  cases rowShape with
  | inl original =>
      have selectedBaseEq : {base.functions[i]! with name := name} = base.functions[i]! := by
        cases h : base.functions[i]!; simp_all
      have unchanged := rewriteStable base.functions[i]! baseMember rowNameInit name
        (Or.inl baseName.symm)
      have rewrittenCurrent : (rewriteFunction current.functions[i]!).1 = current.functions[i]! := by
        rw [original]
        simpa only [selectedBaseEq] using unchanged
      rw [tailModule_functionAt current i currentBound]
      exact rewrittenCurrent
  | inr guarded =>
      obtain ⟨kind, evalName, selectedGuard, _⟩ := guarded
      have rewrittenCurrent : (rewriteFunction current.functions[i]!).1 = current.functions[i]! := by
        rw [selectedGuard]
        exact rewriteCacheGuard base.functions[i]! name slot kind evalName
      rw [tailModule_functionAt current i currentBound]
      exact rewrittenCurrent

private theorem freshNotUsedByBase {base current : Fir.Wasm.Module}
    (stable : RouteStable base current) (name : Name) :
    freshEvaluator current name ∉
      (base.functions.map (·.name) ++ base.imports.filterMap (·.declaration?)) := by
  intro usedByBase
  have usedByCurrent : freshEvaluator current name ∈
      (current.functions.map (·.name) ++ current.imports.filterMap (·.declaration?)) := by
    rcases Array.mem_append.mp usedByBase with functionName | importName
    · obtain ⟨function, functionMem, functionNameEq⟩ := Array.mem_map.mp functionName
      have selectedName : (function.name == freshEvaluator current name) = true := by
        simp [functionNameEq]
      let i := base.functions.findIdx (·.name == freshEvaluator current name)
      have found : base.functions.findIdx? (·.name == freshEvaluator current name) = some i :=
        Array.findIdx?_eq_some_of_exists ⟨function, functionMem, selectedName⟩
      obtain ⟨bound, foundName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      have currentBound : i < current.functions.size :=
        Nat.lt_of_lt_of_le bound stable.extension.size
      have currentName : current.functions[i]!.name = freshEvaluator current name := by
        rw [stable.extension.names i bound]
        rw [atBang bound]
        exact beq_iff_eq.mp foundName
      have currentMem : current.functions[i]! ∈ current.functions := by
        have ordinary := Array.getElem?_eq_some_getElem current.functions i currentBound
        have bang := Array.getElem?_eq_some_getElem! current.functions i currentBound
        exact Array.mem_iff_getElem.mpr ⟨i, currentBound,
          Option.some.inj (ordinary.symm.trans bang)⟩
      have namesMem : current.functions[i]!.name ∈ current.functions.map (·.name) :=
        Array.mem_map.mpr ⟨current.functions[i]!, currentMem, rfl⟩
      rw [currentName] at namesMem
      exact Array.mem_append.mpr (Or.inl namesMem)
    · have currentImportName :
          freshEvaluator current name ∈ current.imports.filterMap (·.declaration?) := by
        rw [stable.extension.imports]
        exact importName
      exact Array.mem_append.mpr (Or.inr currentImportName)
  exact freshEvaluator_not_used current name usedByCurrent

private theorem RouteStable.evaluatorTailStable {base current : Fir.Wasm.Module}
    (stable : RouteStable base current)
    {name : Name} (initMember : name ∈ base.initializers) {slot i : Nat}
    (baseFound : base.functions.findIdx? (·.name == name) = some i)
    (_currentFound : current.functions.findIdx? (·.name == name) = some i)
    (rowShape : current.functions[i]! = base.functions[i]! ∨
      ∃ kind evalName,
        current.functions[i]! = cacheGuard base.functions[i]! name slot kind evalName ∧
        base.functions[i]!.results = #[kind])
    (rewriteStable : ∀ f ∈ base.functions, f.name ∈ base.initializers → ∀ y,
      y = f.name ∨ y ∉
        (base.functions.map (·.name) ++ base.imports.filterMap (·.declaration?)) →
      (rewriteFunction {f with name := y}).1 = {f with name := y}) :
    (rewriteFunction {current.functions[i]! with name := freshEvaluator current name}).1 =
      {current.functions[i]! with name := freshEvaluator current name} := by
  have baseBound := (selected baseFound).1
  have baseName : base.functions[i]!.name = name := beq_iff_eq.mp (selected baseFound).2.1
  have baseMember : base.functions[i]! ∈ base.functions := by
    have ordinary := Array.getElem?_eq_some_getElem base.functions i baseBound
    have bang := Array.getElem?_eq_some_getElem! base.functions i baseBound
    exact Array.mem_iff_getElem.mpr ⟨i, baseBound,
      Option.some.inj (ordinary.symm.trans bang)⟩
  have rowNameInit : base.functions[i]!.name ∈ base.initializers := by
    rw [baseName]
    exact initMember
  cases rowShape with
  | inl original =>
      have fresh := freshNotUsedByBase stable name
      have unchanged := rewriteStable base.functions[i]! baseMember rowNameInit
        (freshEvaluator current name) (Or.inr fresh)
      rw [original]
      exact unchanged
  | inr guarded =>
      obtain ⟨kind, evalName, selectedGuard, _⟩ := guarded
      have unchanged := rewriteCacheGuard
        {base.functions[i]! with name := freshEvaluator current name}
        name slot kind evalName
      rw [selectedGuard]
      simpa [cacheGuard] using unchanged

private theorem tailModule_replace {current : Fir.Wasm.Module}
    {name : Name} {slot i : Nat} (bound : i < current.functions.size)
    (selectedRewrite : (rewriteFunction current.functions[i]!).1 = current.functions[i]!)
    (evaluatorStable :
      (rewriteFunction {current.functions[i]! with name := freshEvaluator current name}).1 =
        {current.functions[i]! with name := freshEvaluator current name})
    (kind : AbiKind) :
    tailModule (replace current i ⟨name, kind, slot, 0, current.functions.size⟩) =
      replace (tailModule current) i ⟨name, kind, slot, 0, current.functions.size⟩ := by
  have mappedSelected : (tailModule current).functions[i]! = current.functions[i]! := by
    simp only [tailModule]
    rw [map_getElem! current.functions (fun f => (rewriteFunction f).1) i bound]
    exact selectedRewrite
  let evalName := freshEvaluator current name
  have evalNameEq : freshEvaluator (tailModule current) name = evalName := by
    simp [evalName, freshEvaluator, tailModule_functionNames, tailModule_imports]
  have loadStable :
      (rewriteFunction (cacheGuard current.functions[i]! name slot kind evalName)).1 =
        cacheGuard current.functions[i]! name slot kind evalName :=
    rewriteCacheGuard current.functions[i]! name slot kind evalName
  have loadCommute :
      (rewriteFunction
        (cacheGuard current.functions[i]! name slot kind (freshEvaluator current name))).1 =
      cacheGuard ((tailModule current).functions[i]!) name slot kind
        (freshEvaluator (tailModule current) name) := by
    rw [evalNameEq]
    rw [mappedSelected]
    exact loadStable
  cases current with
  | mk imports functions exports initializers runtimeOperations closureDispatch
      closureDescriptors memory dataSegments globals =>
      simp only [replace]
      rw [evalNameEq]
      simp only [tailModule, Array.set!_eq_setIfInBounds,
        Array.map_push, Array.map_setIfInBounds, Fir.Wasm.Module.mk.injEq,
        true_and, and_true]
      congr 1
      · simpa [cacheGuard, evalName, evalNameEq, selectedRewrite,
          mappedSelected,
          map_getElem! functions (fun f => (rewriteFunction f).1) i bound] using congrArg
          (fun function =>
            ((functions.map (fun f => (rewriteFunction f).1)).setIfInBounds i function))
          loadCommute
      · simp only [map_getElem! functions (fun f => (rewriteFunction f).1) i bound,
          selectedRewrite]
        exact evaluatorStable

private theorem routeOne_tail_commute {base current : Fir.Wasm.Module}
    {name : Name} {tailOut : Fir.Wasm.Module}
    (stable : RouteStable base current)
    (valid : validateModule base = .ok ())
    (rewriteStable : ∀ f ∈ base.functions, f.name ∈ base.initializers → ∀ y,
      y = f.name ∨ y ∉
        (base.functions.map (·.name) ++ base.imports.filterMap (·.declaration?)) →
      (rewriteFunction {f with name := y}).1 = {f with name := y})
    (tailSuccess : routeOne (tailModule current) name = .ok tailOut) :
    ∃ out, routeOne current name = .ok out ∧ tailModule out = tailOut ∧
      RouteStable base out := by
  cases init : current.initializers.findIdx? (· == name) with
  | none =>
      have tailInit : (tailModule current).initializers.findIdx? (· == name) = none := by
        simp [init]
      have tailOutEq : tailModule current = tailOut := by
        have routed := tailSuccess
        simp [routeOne, init, pure, Except.pure] at routed
        exact routed
      refine ⟨current, ?_, ?_, stable⟩
      · simp [routeOne, init, pure, Except.pure]
      · exact tailOutEq
  | some slot =>
      have initMemberCurrent : name ∈ current.initializers := by
        obtain ⟨bound, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp init
        rw [← beq_iff_eq.mp same]
        exact Array.getElem_mem bound
      have initMemberBase : name ∈ base.initializers := by
        rw [← stable.initializers]
        exact initMemberCurrent
      have slotFoundBase : base.initializers.findIdx? (· == name) = some slot := by
        rw [← stable.initializers]
        exact init
      have tailInit : (tailModule current).initializers.findIdx? (· == name) = some slot := by
        simp [init]
      cases baseFound : base.functions.findIdx? (·.name == name) with
      | none =>
          rcases valid_initializer_covered valid initMemberBase with
            ⟨baseIndex, found⟩ | ⟨baseIndex, baseImport⟩
          · rw [baseFound] at found
            contradiction
          · have currentMissing := stable.imported name baseIndex baseImport baseFound
            have tailMissing : (tailModule current).functions.findIdx? (·.name == name) = none := by
              rw [tailModule_findIdx]
              exact currentMissing
            have tailRoute : routeOne (tailModule current) name = .ok (tailModule current) := by
              simp only [routeOne, tailModule_initializers, init, tailMissing, pure, Except.pure]
            have tailOutEq : tailModule current = tailOut := by
              rw [tailRoute] at tailSuccess
              exact Except.ok.inj tailSuccess
            have currentSuccess : routeOne current name = .ok current := by
              simp [routeOne, init, currentMissing, pure, Except.pure]
            exact ⟨current, currentSuccess, tailOutEq, stable⟩
      | some i =>
          have currentFound : current.functions.findIdx? (·.name == name) = some i :=
            stable.extension.index baseFound
          have rowShape := stable.rows name initMemberBase slot slotFoundBase i baseFound
          have tailFound : (tailModule current).functions.findIdx? (·.name == name) = some i := by
            rw [tailModule_findIdx]
            exact currentFound
          obtain ⟨kind, tailResults, tailOperation, tailShape⟩ :=
            one_internal tailInit tailFound tailSuccess
          have currentBound := (selected currentFound).1
          have rowTailEq := RouteStable.rowTailStable initMemberBase
            baseFound currentFound rowShape rewriteStable
          have selectedRewrite : (rewriteFunction current.functions[i]!).1 = current.functions[i]! :=
            (tailModule_functionAt current i currentBound).symm.trans rowTailEq
          have evaluatorStable := stable.evaluatorTailStable initMemberBase
            baseFound currentFound rowShape rewriteStable
          have resultsTailEq :
              (tailModule current).functions[i]!.results = current.functions[i]!.results := by
            rw [tailModule_functionAt current i currentBound]
            exact (rewriteFunction_preservesHeader current.functions[i]!).2.2.1
          have currentResults : current.functions[i]!.results = #[kind] :=
            resultsTailEq.symm.trans tailResults
          have currentOperation : .cacheSet name kind ∈ current.runtimeOperations := by
            simpa using tailOperation
          obtain ⟨out, currentSuccess⟩ :=
            routeOne_success (name := name) (init := init) (found := currentFound)
              (results := currentResults) (operation := currentOperation)
          obtain ⟨currentKind, currentResults', _, currentShape⟩ :=
            one_internal init currentFound currentSuccess
          have kindEq : currentKind = kind := by
            have sameResults : #[currentKind] = #[kind] := currentResults'.symm.trans currentResults
            simpa using sameResults
          have guardEq :
              hasGuard name slot kind (tailModule current).functions[i]!.body =
                hasGuard name slot kind current.functions[i]!.body := by
            rw [rowTailEq]
          by_cases guard : hasGuard name slot kind current.functions[i]!.body = true
          · have tailGuard : hasGuard name slot kind (tailModule current).functions[i]!.body = true :=
              by rw [guardEq]; exact guard
            have tailOutEq : tailOut = tailModule current := by
              have shape := tailShape 0 (tailModule current).functions.size
              rw [tailGuard] at shape
              exact shape
            have baseOutEq : out = current := by
              have shape := currentShape 0 current.functions.size
              simpa [kindEq, guard] using shape
            have currentSuccess' : routeOne current name = .ok current := by
              rw [baseOutEq] at currentSuccess
              exact currentSuccess
            exact ⟨current, currentSuccess', tailOutEq.symm, stable⟩
          · have tailGuard : hasGuard name slot kind (tailModule current).functions[i]!.body = false := by
              have guardFalse : hasGuard name slot kind current.functions[i]!.body = false := by
                cases h : hasGuard name slot kind current.functions[i]!.body <;> simp_all
              rw [guardEq]
              exact guardFalse
            have tailOutEq : tailOut =
                replace (tailModule current) i
                  ⟨name, kind, slot, 0, (tailModule current).functions.size⟩ := by
              have shape := tailShape 0 (tailModule current).functions.size
              simpa [tailGuard] using shape
            have baseOutEq : out = replace current i
                ⟨name, kind, slot, 0, current.functions.size⟩ := by
              have shape := currentShape 0 current.functions.size
              have guardFalse : hasGuard name slot kind current.functions[i]!.body = false := by
                cases h : hasGuard name slot kind current.functions[i]!.body <;> simp_all
              simpa [kindEq, guardFalse] using shape
            have commute := tailModule_replace (slot := slot) currentBound selectedRewrite
              evaluatorStable kind
            have selectedResults : base.functions[i]!.results = #[kind] := by
              calc
                base.functions[i]!.results = current.functions[i]!.results :=
                  (stable.extension.results i (selected baseFound).1).symm
                _ = #[kind] := currentResults
            refine ⟨out, currentSuccess, ?_, ?_⟩
            · rw [baseOutEq]
              calc
                tailModule (replace current i ⟨name, kind, slot, 0, current.functions.size⟩) =
                    replace (tailModule current) i ⟨name, kind, slot, 0, current.functions.size⟩ := commute
                _ = tailOut := by simpa [tailModule_functionSize] using tailOutEq.symm
            · rw [baseOutEq]
              exact stable.afterReplace slotFoundBase currentFound kind selectedResults

private theorem routeTailFold {base current : Fir.Wasm.Module}
    {remaining : List Name} {tailOut : Fir.Wasm.Module}
    (stable : RouteStable base current)
    (valid : validateModule base = .ok ())
    (rewriteStable : ∀ f ∈ base.functions, f.name ∈ base.initializers → ∀ y,
      y = f.name ∨ y ∉
        (base.functions.map (·.name) ++ base.imports.filterMap (·.declaration?)) →
      (rewriteFunction {f with name := y}).1 = {f with name := y})
    (tailSuccess : remaining.foldlM routeOne (tailModule current) = .ok tailOut) :
    ∃ out, remaining.foldlM routeOne current = .ok out ∧
      tailModule out = tailOut ∧ RouteStable base out := by
  induction remaining generalizing current with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure] at tailSuccess
      injection tailSuccess with tailEq
      exact ⟨current, rfl, tailEq, stable⟩
  | cons name rest ih =>
      rw [List.foldlM_cons] at tailSuccess
      cases first : routeOne (tailModule current) name with
      | error error =>
          simp [first] at tailSuccess
          cases tailSuccess
      | ok tailMid =>
          simp only [first] at tailSuccess
          obtain ⟨mid, firstCurrent, firstTail, stableMid⟩ :=
            routeOne_tail_commute stable valid rewriteStable first
          have restTail : rest.foldlM routeOne (tailModule mid) = .ok tailOut := by
            rw [firstTail]
            exact tailSuccess
          obtain ⟨out, restCurrent, restEq, stableOut⟩ :=
            ih stableMid restTail
          refine ⟨out, ?_, restEq, stableOut⟩
          rw [List.foldlM_cons, firstCurrent]
          exact restCurrent

/-- Exchange the two transformations without adding any condition on which
names may appear in the requested array. -/
theorem route_tailModule_commute {m out : Fir.Wasm.Module}
    {exports : Array Name}
    (tailSuccess : route (tailModule m) exports = .ok out)
    (valid : validateModule m = .ok ())
    (rewriteStable : ∀ f ∈ m.functions, f.name ∈ m.initializers → ∀ y,
      y = f.name ∨ y ∉
        (m.functions.map (·.name) ++ m.imports.filterMap (·.declaration?)) →
      (rewriteFunction {f with name := y}).1 = {f with name := y}) :
    ∃ routed, route m exports = .ok routed ∧ tailModule routed = out := by
  have stable : RouteStable m m := RouteStable.empty
  have tailSuccessList : exports.toList.foldlM routeOne (tailModule m) = .ok out := by
    simpa [route] using tailSuccess
  obtain ⟨routed, routeSuccessList, tailEq, _stableOut⟩ :=
    routeTailFold stable valid rewriteStable tailSuccessList
  refine ⟨routed, ?_, tailEq⟩
  simpa [route] using routeSuccessList

end FirTalos.ExportRoutingRefinement
