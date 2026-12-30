import FirTalos.Binary.PanicCoreRun
import FirTalos.Binary.IncrementPlaced
import FirTalos.Binary.RoutedInstalled
import FirTalos.Binary.CompilerImports

set_option autoImplicit false

namespace FirTalos.Binary.PanicCorePlacement

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary
open FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.HelperStays
open private installPanic validateInput validateOutput from Fir.Wasm.Emit.ResidentPanicReport
open private throw_eq_error from Fir.Wasm.Emit.ResidentPanicReport
open private routeOne singletonResult? from Fir.Wasm.Emit.CachedExport
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private checkPostconditions from Fir.Wasm.Emit.ResidentLinker
open private validateModule_runtimeOps_cover from FirTalos.Binary.CoreHelperStays
open private collectRuntimeOps_of_callsRuntime rewriterMany_preserves_callsRuntime
  from FirTalos.Binary.CoreHelperStays
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

def HasPanicCoreImport (m : Fir.Wasm.Module) : Prop :=
  ∃ imp,
    m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) = some imp

def HasLinkedPanicCore (m : Fir.Wasm.Module) : Prop :=
  ∃ f ∈ m.functions, f.name = ResidentPanicReport.panicFunction.name

private theorem panicCore_free : FirTalos.Linker.Free ResidentPanicReport.panicFunction.name := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro h mem eq
  have none : (ResidentArray.boundsFunctions.all fun h =>
      !(h.name == ResidentPanicReport.panicFunction.name)) = true := by decide +kernel
  have hnot := Array.all_eq_true_iff_forall_mem.mp none h mem
  simp [eq] at hnot

private theorem installPanic_contains
    {m p : Fir.Wasm.Module} {import_ : Fir.Wasm.Import}
    (found : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) =
      some import_)
    (installed : installPanic m = .ok p) :
    ResidentPanicReport.panicFunction ∈ p.functions := by
  unfold installPanic at installed
  rw [found] at installed
  have signature : import_.signature = {
      params := ResidentPanicReport.panicFunction.params.map (·.2),
      results := ResidentPanicReport.panicFunction.results } := by
    by_contra bad
    simp [bad] at installed
  have sigBool : import_.signature == {
      params := ResidentPanicReport.panicFunction.params.map (·.2),
      results := ResidentPanicReport.panicFunction.results } :=
    beq_iff_eq.mpr signature
  simp [sigBool] at installed
  cases installed
  simp

private theorem installFunctions_containsPanic
    {config : ResidentPanicReport.Config} {m p : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {import_ : Fir.Wasm.Import}
    (found : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) =
      some import_)
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    ResidentPanicReport.panicFunction ∈ p.functions := by
  cases stage : installPanic m with
  | error err =>
      unfold ResidentPanicReport.installFunctions at installed
      peel installed
      all_goals
        have hPanic : installPanic m = .ok _ := ‹installPanic m = .ok _›
        rw [stage] at hPanic
        cases hPanic
  | ok q =>
      have memQ := installPanic_contains found stage
      unfold ResidentPanicReport.installFunctions at installed
      simp only [stage, Bind.bind, Except.bind] at installed
      peel installed
      all_goals
        cases installed
        obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same (by assumption)
        exact Array.mem_append_left _ memQ

private theorem installFunctions_input_valid
    {config : ResidentPanicReport.Config} {m p : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor}
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    Fir.Wasm.validateModule m = .ok () := by
  unfold ResidentPanicReport.installFunctions at installed
  peel installed
  all_goals
    have hInput : validateInput m = .ok _ := ‹validateInput m = .ok _›
    unfold validateInput at hInput
    cases hValid : Fir.Wasm.validateModule m with
    | error err => simp [hValid] at hInput
    | ok unit => cases unit; simpa using hValid

private theorem installFunctions_contains_append
    {config : ResidentPanicReport.Config} {m p : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor}
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    ResidentPanicReport.appendFunction d ∈ p.functions := by
  unfold ResidentPanicReport.installFunctions at installed
  peel installed
  cases installed
  obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same (by assumption)
  apply Array.mem_append_right
  simp

private theorem installFunctions_panicImport_signature
    {config : ResidentPanicReport.Config} {m p : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {imp : Fir.Wasm.Import}
    (found : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) =
      some imp)
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    imp.signature = ResidentPanicReport.panicFunction.signature := by
  cases panicStage : installPanic m with
  | error err =>
      unfold ResidentPanicReport.installFunctions at installed
      peel installed
      all_goals
        have hPanic : installPanic m = .ok _ := ‹installPanic m = .ok _›
        rw [panicStage] at hPanic
        cases hPanic
  | ok q =>
      unfold installPanic at panicStage
      rw [found] at panicStage
      have signature : imp.signature = {
          params := ResidentPanicReport.panicFunction.params.map (·.2),
          results := ResidentPanicReport.panicFunction.results } := by
        by_contra bad
        simp [bad] at panicStage
      simpa [Fir.Wasm.Function.signature, ResidentPanicReport.panicFunction] using signature

private theorem panicImport_notInitializer
    {config : ResidentPanicReport.Config} {m p : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (imported : HasPanicCoreImport m)
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    ResidentPanicReport.panicFunction.name ∉ m.initializers := by
  rcases imported with ⟨imp, found⟩
  have signature : imp.signature = ResidentPanicReport.panicFunction.signature :=
    installFunctions_panicImport_signature found installed
  intro member
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  have initValid := Array.all_eq_true_iff_forall_mem.mp summary.2
    ResidentPanicReport.panicFunction.name member
  have lookup : m.callSignature? (.declaration ResidentPanicReport.panicFunction.name) =
      some imp.signature := by
    simp [Fir.Wasm.Module.callSignature?, found]
  rw [lookup, signature] at initValid
  simp [Fir.Wasm.Function.signature, ResidentPanicReport.panicFunction] at initValid
  

private theorem routeOne_keeps_nonInitializer
    {m out : Fir.Wasm.Module} {name : Name} {f : Fir.Wasm.Function}
    (member : f ∈ m.functions)
    (notInitializer : f.name ∉ m.initializers)
    (routed : routeOne m name = .ok out) :
    f ∈ out.functions := by
  cases slotFound : m.initializers.findIdx? (· == name) with
  | none =>
      simp [routeOne, slotFound] at routed
      cases routed
      exact member
  | some slot =>
      have nameInitializer : name ∈ m.initializers := by
        obtain ⟨below, equal, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp slotFound
        have row : m.initializers[slot] = name := beq_iff_eq.mp equal
        exact row.symm ▸ Array.mem_of_getElem?
          (by simpa [row] using Array.getElem?_eq_getElem (i := slot) below)
      have nameDifferent : name ≠ f.name := by
        intro same
        subst name
        exact notInitializer nameInitializer
      cases functionFound : m.functions.findIdx? (·.name == name) with
      | none =>
          simp [routeOne, slotFound, functionFound] at routed
          cases routed
          exact member
      | some selected =>
          cases resultKind : singletonResult? m.functions[selected]!.results with
          | none =>
              simp [routeOne, slotFound, functionFound, resultKind] at routed
          | some kind =>
              cases operation : m.runtimeOperations.contains (.cacheSet name kind) with
              | false =>
                  have operationAbsent : ¬ RuntimeOp.cacheSet name kind ∈ m.runtimeOperations := by
                    intro mem
                    have present : m.runtimeOperations.contains (.cacheSet name kind) = true :=
                      Array.contains_eq_true_of_mem mem
                    rw [operation] at present
                    contradiction
                  simp [routeOne, slotFound, functionFound, resultKind, operationAbsent] at routed
                  exfalso
                  change Except.error _ = Except.ok out at routed
                  cases routed
              | true =>
                  have operationPresent : RuntimeOp.cacheSet name kind ∈ m.runtimeOperations :=
                    Array.mem_of_contains_eq_true operation
                  simp [routeOne, slotFound, functionFound, resultKind, operationPresent] at routed
                  split at routed
                  · split at routed
                    · injection routed with outEq
                      subst out
                      exact member
                    · injection routed with outEq
                      subst out
                      obtain ⟨index, below, row⟩ := Array.mem_iff_getElem.mp member
                      have indexDifferent : selected ≠ index := by
                        intro sameIndex
                        subst index
                        have selectedBelow : selected < m.functions.size :=
                          (Array.findIdx?_eq_some_iff_findIdx_eq.mp functionFound).1
                        have selectedName : m.functions[selected]!.name = name := by
                          have h := (Array.findIdx?_eq_some_iff_getElem.mp functionFound).2.1
                          simpa only [getElem!_pos, selectedBelow] using beq_iff_eq.mp h
                        have rowBang : m.functions[selected]! = f := by
                          simpa [below] using row
                        have same : name = f.name := by rw [← rowBang]; exact selectedName.symm
                        exact nameDifferent same
                      apply Array.mem_push_of_mem
                      apply Array.mem_of_getElem? (i := index)
                      rw [Array.getElem?_setIfInBounds]
                      simp [indexDifferent, Array.getElem?_eq_getElem (i := index) below, row]
                  · injection routed with outEq
                    subst out
                    obtain ⟨index, below, row⟩ := Array.mem_iff_getElem.mp member
                    have indexDifferent : selected ≠ index := by
                      intro sameIndex
                      subst index
                      have selectedBelow : selected < m.functions.size :=
                        (Array.findIdx?_eq_some_iff_findIdx_eq.mp functionFound).1
                      have selectedName : m.functions[selected]!.name = name := by
                        have h := (Array.findIdx?_eq_some_iff_getElem.mp functionFound).2.1
                        simpa only [getElem!_pos, selectedBelow] using beq_iff_eq.mp h
                      have rowBang : m.functions[selected]! = f := by
                        simpa [below] using row
                      have same : name = f.name := by rw [← rowBang]; exact selectedName.symm
                      exact nameDifferent same
                    apply Array.mem_push_of_mem
                    apply Array.mem_of_getElem? (i := index)
                    rw [Array.getElem?_setIfInBounds]
                    simp [indexDifferent, Array.getElem?_eq_getElem (i := index) below, row]

private theorem routeList_keeps_nonInitializer
    (names : List Name) {m out : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (member : f ∈ m.functions)
    (notInitializer : f.name ∉ m.initializers)
    (routed : names.foldlM routeOne m = .ok out) :
    f ∈ out.functions := by
  induction names generalizing m f with
  | nil => cases routed; exact member
  | cons name names ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at routed
      cases step : routeOne m name with
      | error error => simp [step] at routed
      | ok next =>
          have memberNext := routeOne_keeps_nonInitializer member notInitializer step
          have notInitializerNext : f.name ∉ next.initializers := by
            rw [Fir.Wasm.Emit.CachedExport.routeOne_preserves_initializers m name next step]
            exact notInitializer
          apply ih memberNext notInitializerNext
          simpa [step] using routed

private theorem route_keeps_nonInitializer
    {names : Array Name} {m out : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (member : f ∈ m.functions)
    (notInitializer : f.name ∉ m.initializers)
    (routed : CachedExport.route m names = .ok out) :
    f ∈ out.functions := by
  change names.foldlM routeOne m = .ok out at routed
  rw [← Array.foldlM_toList] at routed
  exact routeList_keeps_nonInitializer names.toList member notInitializer routed

private theorem routeOne_keeps_name
    {m out : Fir.Wasm.Module} {name : Name} {f : Fir.Wasm.Function}
    (member : f ∈ m.functions)
    (routed : routeOne m name = .ok out) :
    ∃ current ∈ out.functions, current.name = f.name := by
  obtain ⟨index, below, oldAt⟩ := Array.mem_iff_getElem.mp member
  have shape := Fir.Wasm.Emit.CachedExport.routeOne_preserves_functionShape
    m name index out routed below
  change out.functions[index]?.map (fun current =>
      (current.name, current.params, current.results)) =
    m.functions[index]?.map (fun current =>
      (current.name, current.params, current.results)) at shape
  have oldAt? : m.functions[index]? = some f := by
    simpa [oldAt] using Array.getElem?_eq_some_getElem m.functions index below
  rw [oldAt?] at shape
  cases newAt : out.functions[index]? with
  | none => simp [newAt] at shape
  | some current =>
      have sameShape : (current.name, current.params, current.results) =
          (f.name, f.params, f.results) :=
        Option.some.inj (by simpa [newAt] using shape)
      have sameName : current.name = f.name := congrArg Prod.fst sameShape
      have outBelow : index < out.functions.size :=
        Nat.lt_of_lt_of_le below
          (Fir.Wasm.Emit.CachedExport.routeOne_functionSize_le m name out routed)
      have currentAt : out.functions[index] = current :=
        Option.some.inj
          ((Array.getElem?_eq_some_getElem out.functions index outBelow).symm.trans newAt)
      exact ⟨current, Array.mem_iff_getElem.mpr ⟨index, outBelow, currentAt⟩, sameName⟩

private theorem routeList_keeps_name
    (names : List Name) {m out : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (member : f ∈ m.functions)
    (routed : names.foldlM routeOne m = .ok out) :
    ∃ current ∈ out.functions, current.name = f.name := by
  induction names generalizing m f with
  | nil => cases routed; exact ⟨f, member, rfl⟩
  | cons name names ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at routed
      cases step : routeOne m name with
      | error error => simp [step] at routed
      | ok next =>
          obtain ⟨nextFunction, nextMem, nextName⟩ := routeOne_keeps_name member step
          obtain ⟨finalFunction, finalMem, finalName⟩ := ih nextMem (by simpa [step] using routed)
          exact ⟨finalFunction, finalMem, finalName.trans nextName⟩

private theorem route_keeps_name
    {names : Array Name} {m out : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (member : f ∈ m.functions)
    (routed : CachedExport.route m names = .ok out) :
    ∃ current ∈ out.functions, current.name = f.name := by
  change names.foldlM routeOne m = .ok out at routed
  rw [← Array.foldlM_toList] at routed
  exact routeList_keeps_name names.toList member routed

private theorem panicFunction_no_self_tail :
    containsDirectSelfTailCall ResidentPanicReport.panicFunction
      ResidentPanicReport.panicFunction.body = false := by
  decide +kernel

private theorem panicFunction_tail_same {f : Fir.Wasm.Function}
    (same : HelperStays.Same ResidentPanicReport.panicFunction f) :
    HelperStays.Same ResidentPanicReport.panicFunction (TailCall.rewriteFunction f).1 := by
  have noSelf : containsDirectSelfTailCall f f.body = false := by
    rw [same.body, HelperStays.tail_congr same.name same.results]
    exact panicFunction_no_self_tail
  unfold TailCall.rewriteFunction
  rw [noSelf]
  exact same

private theorem front_panicFunction_same
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (imported : HasPanicCoreImport m)
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d))
    (front : FirTalos.Linker.Front policy p s) :
    ∃ f ∈ s.functions, HelperStays.Same ResidentPanicReport.panicFunction f := by
  have valid : Fir.Wasm.validateModule m = .ok () := installFunctions_input_valid installed
  rcases imported with ⟨imp, found⟩
  have panicMem : ResidentPanicReport.panicFunction ∈ p.functions :=
    installFunctions_containsPanic found installed
  have installedShape := FirTalos.RoutedOps.installed_shape valid installed
  have panicNotInit : ResidentPanicReport.panicFunction.name ∉ p.initializers := by
    rw [installedShape.1]
    exact panicImport_notInitializer valid ⟨imp, found⟩ installed
  rcases front with ⟨routed, routeStage, tailStage, _⟩
  have routedMem : ResidentPanicReport.panicFunction ∈ routed.functions := by
    cases pubCase : policy.publicExports with
    | none =>
        rw [pubCase] at routeStage
        subst routed
        exact panicMem
    | some names =>
        rw [pubCase] at routeStage
        exact route_keeps_nonInitializer panicMem panicNotInit routeStage
  let typedFunction := ResidentCallSite.refineFunctionLocals
      (availableCallSiteRewrites policy.steps routed) ResidentPanicReport.panicFunction
  have typedSame : HelperStays.Same ResidentPanicReport.panicFunction typedFunction :=
    HelperStays.refine_same _ ResidentPanicReport.panicFunction
  have typedMem : typedFunction ∈
      (FirTalos.Linker.typed policy routed).functions := by
    unfold FirTalos.Linker.typed
    exact Array.mem_map_of_mem routedMem
  let specializedFunction := ResidentRelease.specializeCheckedDecrementFunction typedFunction
  have specializedSame : HelperStays.Same ResidentPanicReport.panicFunction specializedFunction := by
    have eq := ResidentRelease.specializeCheckedDecrementFunction_eq typedFunction
    simpa [specializedFunction, eq] using typedSame
  have specializedMem : specializedFunction ∈
      (ResidentRelease.specializeCheckedDecrements (FirTalos.Linker.typed policy routed)).functions := by
    unfold ResidentRelease.specializeCheckedDecrements
    exact Array.mem_map_of_mem typedMem
  have preFacts : ∃ f ∈
      (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements (FirTalos.Linker.typed policy routed)
      else FirTalos.Linker.typed policy routed).functions,
      HelperStays.Same ResidentPanicReport.panicFunction f := by
    by_cases hasRelease : policy.steps.contains .releases = true
    · exact ⟨specializedFunction, by simpa [hasRelease] using specializedMem, specializedSame⟩
    · exact ⟨typedFunction, by simpa [hasRelease] using typedMem, typedSame⟩
  rcases ResidentLinker.sourceTailCalls_ok tailStage with noTailRewrite | tailRewrite
  · rw [noTailRewrite]
    exact preFacts
  · rw [tailRewrite]
    rcases preFacts with ⟨f, member, same⟩
    refine ⟨(TailCall.rewriteFunction f).1,
      Array.mem_map_of_mem member, panicFunction_tail_same same⟩

private theorem front_keeps_name
    {policy : ResidentLinker.Policy} {m s : Fir.Wasm.Module} {name : Name}
    (initial : ∃ f ∈ m.functions, f.name = name)
    (front : FirTalos.Linker.Front policy m s) :
    ∃ f ∈ s.functions, f.name = name := by
  rcases front with ⟨routed, routeStage, tailStage, _⟩
  obtain ⟨sourceFunction, sourceMem, sourceName⟩ := initial
  have routedName : ∃ f ∈ routed.functions, f.name = name := by
    cases pubCase : policy.publicExports with
    | none =>
        rw [pubCase] at routeStage
        subst routed
        exact ⟨sourceFunction, sourceMem, sourceName⟩
    | some names =>
        rw [pubCase] at routeStage
        obtain ⟨f, mem, same⟩ := route_keeps_name sourceMem routeStage
        exact ⟨f, mem, same.trans sourceName⟩
  rcases routedName with ⟨routedFunction, routedMem, routedName⟩
  let typedFunction := ResidentCallSite.refineFunctionLocals
      (availableCallSiteRewrites policy.steps routed) routedFunction
  have typedMem : typedFunction ∈ (FirTalos.Linker.typed policy routed).functions := by
    unfold FirTalos.Linker.typed
    exact Array.mem_map_of_mem routedMem
  have typedName : typedFunction.name = name := by
    rw [(HelperStays.refine_same _ routedFunction).name, routedName]
  let specializedFunction := ResidentRelease.specializeCheckedDecrementFunction typedFunction
  have specializedMem : specializedFunction ∈
      (ResidentRelease.specializeCheckedDecrements (FirTalos.Linker.typed policy routed)).functions := by
    unfold ResidentRelease.specializeCheckedDecrements
    exact Array.mem_map_of_mem typedMem
  have specializedName : specializedFunction.name = name := by
    change (ResidentRelease.specializeCheckedDecrementFunction typedFunction).name = name
    rw [ResidentRelease.specializeCheckedDecrementFunction_eq]
    exact typedName
  have preFacts : ∃ f ∈
      (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements (FirTalos.Linker.typed policy routed)
      else FirTalos.Linker.typed policy routed).functions,
      f.name = name := by
    by_cases hasRelease : policy.steps.contains .releases = true
    · exact ⟨specializedFunction, by simpa [hasRelease] using specializedMem, specializedName⟩
    · exact ⟨typedFunction, by simpa [hasRelease] using typedMem, typedName⟩
  rcases ResidentLinker.sourceTailCalls_ok tailStage with noTailRewrite | tailRewrite
  · rw [noTailRewrite]
    exact preFacts
  · rw [tailRewrite]
    rcases preFacts with ⟨f, member, sameName⟩
    have tailName : (TailCall.rewriteFunction f).1.name = f.name := by
      unfold TailCall.rewriteFunction
      split <;> rfl
    exact ⟨(TailCall.rewriteFunction f).1, Array.mem_map_of_mem member,
      tailName.trans sameName⟩

private theorem installFunctions_append_name
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d))
    (front : FirTalos.Linker.Front policy p s) :
    ∃ f ∈ s.functions, f.name = ResidentPanicReport.appendName := by
  apply front_keeps_name
    (name := ResidentPanicReport.appendName)
    ⟨ResidentPanicReport.appendFunction d,
      installFunctions_contains_append installed, by simp [ResidentPanicReport.appendFunction]⟩
    front

private theorem checkPostconditions_runtimeOperations_empty
    {policy : ResidentLinker.Policy} {module : Fir.Wasm.Module}
    (required : policy.requireNoRuntimeOperations = true)
    (success : checkPostconditions policy module = .ok ()) :
    module.runtimeOperations = #[] := by
  by_cases empty : module.runtimeOperations = #[]
  · exact empty
  · unfold checkPostconditions at success
    simp only [Bind.bind, Except.bind, Except.mapError] at success
    repeat' first
      | split at success
      | simp_all
    all_goals
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at success
      simp [required, empty] at success

private theorem linkModule_runtimeOperations_empty
    {policy : ResidentLinker.Policy} {module out : Fir.Wasm.Module}
    (required : policy.requireNoRuntimeOperations = true)
    (success : ResidentLinker.linkModule policy module = .ok out) :
    out.runtimeOperations = #[] := by
  by_cases empty : out.runtimeOperations = #[]
  · exact empty
  · unfold ResidentLinker.linkModule at success
    simp only [Bind.bind, Except.bind, Except.mapError] at success
    repeat' first
      | split at success
      | simp_all
    all_goals
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at success
      subst out
      exact empty (checkPostconditions_runtimeOperations_empty required (by assumption))

private theorem validateOutput_runtimeOperations
    {module final : Fir.Wasm.Module}
    (success : validateOutput module = .ok final) :
    final.runtimeOperations = module.runtimeOperations := by
  cases valid : Fir.Wasm.validateModule module with
  | error error => simp [validateOutput, valid, Except.map, Except.mapError] at success
  | ok _ =>
      simp [validateOutput, valid, Except.map, Except.mapError] at success
      cases success
      rfl

private theorem validateOutput_valid
    {module final : Fir.Wasm.Module}
    (success : validateOutput module = .ok final) :
    Fir.Wasm.validateModule final = .ok () := by
  cases valid : Fir.Wasm.validateModule module with
  | error error => simp [validateOutput, valid, Except.map, Except.mapError] at success
  | ok _ =>
      simp [validateOutput, valid, Except.map, Except.mapError] at success
      cases success
      exact valid

private theorem reserveRange_runtimeOperations
    (descriptor : ResidentPanicReport.Descriptor)
    (module final : Fir.Wasm.Module)
    (success : ResidentPanicReport.reserveRange descriptor module = .ok final) :
    final.runtimeOperations = module.runtimeOperations := by
  unfold ResidentPanicReport.reserveRange at success
  simp only [Bind.bind, Except.bind] at success
  repeat' first
    | split at success
    | simp_all [Bind.bind, Except.bind, throw_eq_error]
  all_goals
    simpa using validateOutput_runtimeOperations success

private theorem reserveRange_valid
    (descriptor : ResidentPanicReport.Descriptor)
    (module final : Fir.Wasm.Module)
    (success : ResidentPanicReport.reserveRange descriptor module = .ok final) :
    Fir.Wasm.validateModule final = .ok () := by
  unfold ResidentPanicReport.reserveRange at success
  simp only [Bind.bind, Except.bind] at success
  repeat' first
    | split at success
    | simp_all [Bind.bind, Except.bind, throw_eq_error]
  all_goals
    exact validateOutput_valid success

private theorem installBounds_runtimeOperations
    (descriptor : ResidentPanicReport.Descriptor) (module : Fir.Wasm.Module) :
    (ResidentPanicReport.installBounds descriptor module).runtimeOperations =
      module.runtimeOperations := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split <;> rfl

private theorem residentLink_runtimeOperations_empty
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {module out : Fir.Wasm.Module} {descriptor : ResidentPanicReport.Descriptor}
    (required : policy.requireNoRuntimeOperations = true)
    (success : ResidentPanicReport.link config policy module = .ok (out, descriptor)) :
    out.runtimeOperations = #[] := by
  cases installed : ResidentPanicReport.installFunctions config module with
  | error error =>
      simp [ResidentPanicReport.link, installed, Bind.bind, Except.bind,
        Except.mapError] at success
  | ok pair =>
      obtain ⟨prepared, actualDescriptor⟩ := pair
      cases linked : ResidentLinker.linkModule
          { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }
          prepared with
      | error error =>
          simp [ResidentPanicReport.link, installed, linked, Bind.bind, Except.bind,
            Except.mapError] at success
      | ok intermediate =>
          cases reserved : ResidentPanicReport.reserveRange actualDescriptor
              (ResidentPanicReport.installBounds actualDescriptor intermediate) with
          | error error =>
              simp [ResidentPanicReport.link, installed, linked, reserved,
                Bind.bind, Except.bind, Except.mapError] at success
          | ok final =>
              simp [ResidentPanicReport.link, installed, linked, reserved,
                Bind.bind, Except.bind, Except.mapError] at success
              cases success
              have middleEmpty : intermediate.runtimeOperations = #[] :=
                linkModule_runtimeOperations_empty (policy :=
                  { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) })
                  (by simpa using required) linked
              have reserveOps := reserveRange_runtimeOperations descriptor
                (ResidentPanicReport.installBounds descriptor intermediate) out reserved
              rw [reserveOps, installBounds_runtimeOperations, middleEmpty]

private theorem residentLink_valid
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {module out : Fir.Wasm.Module} {descriptor : ResidentPanicReport.Descriptor}
    (success : ResidentPanicReport.link config policy module = .ok (out, descriptor)) :
    Fir.Wasm.validateModule out = .ok () := by
  cases installed : ResidentPanicReport.installFunctions config module with
  | error error =>
      simp [ResidentPanicReport.link, installed, Bind.bind, Except.bind] at success
  | ok pair =>
      obtain ⟨prepared, actualDescriptor⟩ := pair
      cases linked : ResidentLinker.linkModule
          { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }
          prepared with
      | error error =>
          simp [ResidentPanicReport.link, installed, linked, Bind.bind, Except.bind,
            Except.mapError] at success
      | ok intermediate =>
          cases reserved : ResidentPanicReport.reserveRange actualDescriptor
              (ResidentPanicReport.installBounds actualDescriptor intermediate) with
          | error error =>
              simp [ResidentPanicReport.link, installed, linked, reserved,
                Bind.bind, Except.bind, Except.mapError] at success
          | ok final =>
              simp [ResidentPanicReport.link, installed, linked, reserved,
                Bind.bind, Except.bind, Except.mapError] at success
              cases success
              exact reserveRange_valid descriptor
                (ResidentPanicReport.installBounds descriptor intermediate) out reserved

private theorem panicSource_callsRuntime (op : RuntimeOp)
    (known : op = .inc 1 true ∨ op = .dec 1 false none) :
    CallsRuntime op ResidentPanicReport.panicFunction.body := by
  rcases known with rfl | rfl <;>
    simp [CallsRuntime, CallsRuntimeOne, ResidentPanicReport.panicFunction]

private theorem callsRuntime_subst_of_identity {op : RuntimeOp} (c : FirTalos.Linker.Code)
    (identity : c (.runtime op) = [.call (.runtime op)])
    {body : List Fir.Wasm.Instruction} (calls : CallsRuntime op body) :
    CallsRuntime op (FirTalos.Linker.subst c body) := by
  have rewrite : HelperStays.RewriterMany (FirTalos.Linker.subst c)
      (FirTalos.Linker.substOne c) := by
    constructor
    · exact FirTalos.Linker.subst_flatMap c
    · intro l b
      simp only [FirTalos.Linker.substOne]
    · intro l b
      simp only [FirTalos.Linker.substOne]
    · intro a b
      simp only [FirTalos.Linker.substOne]
    · intro instruction a b d e
      cases instruction <;> first
        | exact absurd rfl (a _)
        | exact absurd rfl (b _ _)
        | exact absurd rfl (d _ _)
        | exact absurd rfl (e _ _)
        | (simp [FirTalos.Linker.substOne])
  apply rewriterMany_preserves_callsRuntime rewrite
  · simp [FirTalos.Linker.substOne, identity, CallsRuntime, CallsRuntimeOne]
  · exact calls

mutual
private theorem callsRuntime_regl {ρ : Nat → Nat} {op : RuntimeOp} :
    ∀ body : List Fir.Wasm.Instruction,
      CallsRuntime op (FirTalos.Linker.regl ρ body) ↔ CallsRuntime op body
  | [] => by simp [FirTalos.Linker.regl, CallsRuntime]
  | instruction :: body => by
      simp only [FirTalos.Linker.regl, CallsRuntime]
      rw [callsRuntime_reglOne (ρ := ρ) (op := op) instruction,
        callsRuntime_regl (ρ := ρ) (op := op) body]
  termination_by body => sizeOf body

private theorem callsRuntime_reglOne {ρ : Nat → Nat} {op : RuntimeOp} :
    ∀ instruction : Fir.Wasm.Instruction,
      CallsRuntimeOne op (FirTalos.Linker.reglOne ρ instruction) ↔
        CallsRuntimeOne op instruction
  | instruction => by
      cases hI : instruction
      all_goals change CallsRuntimeOne op (FirTalos.Linker.reglOne ρ instruction) ↔
        CallsRuntimeOne op instruction
      all_goals subst instruction
      case call target =>
        cases hI
        simp [FirTalos.Linker.reglOne]
      case block label body =>
        cases hI
        simpa only [FirTalos.Linker.reglOne, CallsRuntimeOne] using
          (callsRuntime_regl (ρ := ρ) (op := op) body)
      case loop label body =>
        cases hI
        simpa only [FirTalos.Linker.reglOne, CallsRuntimeOne] using
          (callsRuntime_regl (ρ := ρ) (op := op) body)
      case ifElse yes no =>
        cases hI
        simp only [FirTalos.Linker.reglOne, CallsRuntimeOne]
        apply Iff.intro
        · intro h
          rcases h with hy | hn
          · exact Or.inl ((callsRuntime_regl (ρ := ρ) (op := op) yes).mp hy)
          · exact Or.inr ((callsRuntime_regl (ρ := ρ) (op := op) no).mp hn)
        · intro h
          rcases h with hy | hn
          · exact Or.inl ((callsRuntime_regl (ρ := ρ) (op := op) yes).mpr hy)
          · exact Or.inr ((callsRuntime_regl (ρ := ρ) (op := op) no).mpr hn)
      all_goals cases hI
      all_goals simp [FirTalos.Linker.reglOne, CallsRuntimeOne]
  termination_by instruction => sizeOf instruction
end

private theorem panicCall_not_identity
    {out : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    {source final : Fir.Wasm.Function}
    (sourceSame : HelperStays.Same ResidentPanicReport.panicFunction source)
    (placed : FirTalos.Linker.Placed c ρ source final)
    (finalMember : final ∈ out.functions)
    (valid : Fir.Wasm.validateModule out = .ok ())
    (empty : out.runtimeOperations = #[])
    (op : RuntimeOp)
    (known : op = .inc 1 true ∨ op = .dec 1 false none) :
    c (.runtime op) ≠ [.call (.runtime op)] := by
  intro identity
  have sourceCall : CallsRuntime op source.body := by
    rw [sourceSame.body]
    exact panicSource_callsRuntime op known
  have substituted := callsRuntime_subst_of_identity c identity sourceCall
  have finalCall : CallsRuntime op final.body := by
    rw [placed.body]
    exact (callsRuntime_regl (ρ := ρ) (op := op) _).mpr substituted
  have inCollected := collectRuntimeOps_of_callsRuntime finalMember finalCall
  have inRuntime := (validateModule_runtimeOps_cover valid op).mp inCollected
  rw [empty] at inRuntime
  simp at inRuntime

/- Derive the actual panic helper shape and its two specialized runtime-call
rewrites from a successful report link. The retained panic function is the
only extra condition: ordinary linking can preserve its source body only when
the corresponding function is present in the linked module. -/
theorem linkedPanicShape_of_residentLink
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (planned : policy.validateEachStep = false)
    (noRuntimeOperations : policy.requireNoRuntimeOperations = true)
    (imported : HasPanicCoreImport m)
    (success : ResidentPanicReport.link config policy m = .ok (out, d))
    (retained : HasLinkedPanicCore out) :
    ∃ (c : FirTalos.Linker.Code) (ρ : Nat → Nat) (increment release : Name)
      (f : Fir.Wasm.Function),
      f ∈ out.functions ∧ f.name = ResidentPanicReport.panicFunction.name ∧
      PanicCoreRun.LinkedPanicShape increment release f ∧
      Resolved Increments IsIncrement out c ρ ∧
      Resolved Decrements IsDecrement out c ρ ∧
      c (.runtime (.inc 1 true)) = [.call (.declaration increment)] ∧
      c (.declaration ResidentPanicReport.appendName) =
        [.call (.declaration ResidentPanicReport.appendName)] ∧
      c (.runtime (.dec 1 false none)) = [.call (.declaration release)] := by
  obtain ⟨p, s, installed, front, c, ρ, codeShape, resolvedInc, resolvedDec⟩ :=
    HelperStays.link_counts planned success
  obtain ⟨source, sourceMember, sourceSame⟩ := front_panicFunction_same imported installed front
  have sourceFree : FirTalos.Linker.Free source.name := by
    rw [sourceSame.name]
    exact panicCore_free
  obtain ⟨final, finalMember, finalName⟩ := retained
  have finalSourceName : final.name = source.name := by
    exact finalName.trans sourceSame.name.symm
  obtain ⟨finalPlaced, finalPlacedMember, placed⟩ :=
    (codeShape source sourceMember sourceFree).2 ⟨final, finalMember, finalSourceName⟩
  have panicAtOutput : Fir.Wasm.validateModule out = .ok () := residentLink_valid success
  have noRuntime : out.runtimeOperations = #[] :=
    residentLink_runtimeOperations_empty noRuntimeOperations success
  have incNotIdentity := panicCall_not_identity sourceSame placed finalPlacedMember
    panicAtOutput noRuntime (.inc 1 true) (Or.inl rfl)
  have decNotIdentity := panicCall_not_identity sourceSame placed finalPlacedMember
    panicAtOutput noRuntime (.dec 1 false none) (Or.inr rfl)
  obtain ⟨increment, incrementCode⟩ :=
    PanicCoreRun.incrementCall_of_resolved resolvedInc incNotIdentity
  obtain ⟨release, releaseCode⟩ :=
    PanicCoreRun.releaseCall_of_resolved resolvedDec decNotIdentity
  obtain ⟨appendSource, appendMember, appendName⟩ :=
    front_keeps_name (name := ResidentPanicReport.appendName)
      ⟨ResidentPanicReport.appendFunction d,
        installFunctions_contains_append installed, by
          simp [ResidentPanicReport.appendFunction, ResidentPanicReport.appendName]⟩
      front
  have appendFree : FirTalos.Linker.Free appendSource.name := by
    rw [appendName]
    exact PanicCoreRun.panicAppendName_free
  have appendCode : c (.declaration ResidentPanicReport.appendName) =
      [.call (.declaration ResidentPanicReport.appendName)] := by
    rw [← appendName]
    exact (codeShape appendSource appendMember appendFree).1
  have finalPlacedName : finalPlaced.name = ResidentPanicReport.panicFunction.name := by
    exact placed.name.trans sourceSame.name
  refine ⟨c, ρ, increment, release, finalPlaced, finalPlacedMember, finalPlacedName,
    PanicCoreRun.linkedPanicShape_of_placed sourceSame placed incrementCode appendCode releaseCode,
    resolvedInc, resolvedDec, incrementCode, appendCode, releaseCode⟩

end FirTalos.Binary.PanicCorePlacement
