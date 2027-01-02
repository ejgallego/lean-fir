module

public import FirTalos.Binary.PanicCoreRun
public import FirTalos.Binary.IncrementPlaced
public import FirTalos.Binary.ImportlessLayout
public import FirTalos.Binary.RoutedInstalled
public import FirTalos.Binary.CompilerImports
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.CoreHelperStays
import all FirTalos.ExportRoutingRefinementRoute
import all Fir.Wasm.Emit.ResidentArray

/-!
The wrapper survives routing because a panic call cannot be a lazy initializer.
After linking, validation and the compiled module's empty runtime table rule
out leaving either reference-counting operation as an unresolved call.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCorePlacement

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary
open FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.HelperStays
open FirTalos.Binary.CompiledAbi
open FirTalos.ExportRoutingRefinement
open private installPanic_panicCore_mem validateInput from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private one_internal from FirTalos.ExportRoutingRefinementRoute
open private validateModule_runtimeOps_cover collectRuntimeOps_of_callsRuntime callsRuntime_append
  from FirTalos.Binary.CoreHelperStays

def HasPanicCoreImport (m : Fir.Wasm.Module) : Prop :=
  ∃ imp,
    m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) = some imp

def HasLinkedPanicCore (m : Fir.Wasm.Module) : Prop :=
  ∃ f ∈ m.functions, f.name = ResidentPanicReport.panicFunction.name

private theorem panicCore_free : FirTalos.Linker.Free ResidentPanicReport.panicFunction.name := by
  refine ⟨by decide_names, by decide_names, ?_⟩
  intro h mem eq
  have none : (ResidentArray.boundsFunctions.all fun h =>
      !(h.name == ResidentPanicReport.panicFunction.name)) = true := by decide_names
  have hnot := Array.all_eq_true_iff_forall_mem.mp none h mem
  simp [eq] at hnot

/-- Invert installation once for the signature, input validity and both
functions. These facts all come from the same import and descriptor. -/
private theorem installed_panic
    {config : ResidentPanicReport.Config} {m p : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {imp : Fir.Wasm.Import}
    (found : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) =
      some imp)
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    Fir.Wasm.validateModule m = .ok () ∧
    imp.signature = ResidentPanicReport.panicFunction.signature ∧
    ResidentPanicReport.panicFunction ∈ p.functions ∧
    ResidentPanicReport.appendFunction d ∈ p.functions := by
  unfold ResidentPanicReport.installFunctions at installed
  peel installed
  cases installed
  have input := mapError_ok ‹validateInput m = .ok _›
  obtain ⟨rfl, _⟩ := output_same (by assumption)
  have panics := ‹installPanic m = .ok _›
  obtain ⟨sig, hMem⟩ := installPanic_panicCore_mem panics
    (Array.mem_of_find?_eq_some found) (by simpa using Array.find?_some found)
  refine ⟨input, sig, Array.mem_append_left _ hMem, ?_⟩
  apply Array.mem_append_right
  simp

private theorem panicImport_notInitializer
    {m : Fir.Wasm.Module} {imp : Fir.Wasm.Import}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (found : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) =
      some imp)
    (signature : imp.signature = ResidentPanicReport.panicFunction.signature) :
    ResidentPanicReport.panicFunction.name ∉ m.initializers := by
  intro member
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  have initValid := Array.all_eq_true_iff_forall_mem.mp summary.2
    ResidentPanicReport.panicFunction.name member
  have lookup : m.callSignature? (.declaration ResidentPanicReport.panicFunction.name) =
      some imp.signature := by
    simp [Fir.Wasm.Module.callSignature?, found]
  rw [lookup, signature] at initValid
  simp [Fir.Wasm.Function.signature, ResidentPanicReport.panicFunction, ResidentPanicReport.panicFunctionFor] at initValid

private theorem routeOne_keeps_nonInitializer
    {m out : Fir.Wasm.Module} {name : Name} {f : Fir.Wasm.Function}
    (member : f ∈ m.functions)
    (notInitializer : f.name ∉ m.initializers)
    (routed : routeOne m name = .ok out) :
    f ∈ out.functions := by
  cases init : m.initializers.findIdx? (· == name) with
  | none =>
    simp [routeOne, init] at routed
    cases routed
    exact member
  | some slot =>
    cases found : m.functions.findIdx? (·.name == name) with
    | none =>
      simp [routeOne, init, found] at routed
      cases routed
      exact member
    | some i =>
      obtain ⟨_, _, _, out⟩ := one_internal init found routed
      have step := out 0 0
      split at step
      · exact step.symm ▸ member
      · rw [step]
        obtain ⟨j, below, same⟩ := Array.mem_iff_getElem.mp member
        have different : j ≠ i := by
          rintro rfl
          obtain ⟨_, matchFn, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
          obtain ⟨_, matchInit, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp init
          apply notInitializer
          rw [← same, beq_iff_eq.mp matchFn, ← beq_iff_eq.mp matchInit]
          exact Array.getElem_mem _
        apply Array.mem_of_getElem? (i := j)
        rw [Array.getElem?_eq_some_getElem! _ _ (by simp; omega), replace_old _ below different,
          ← Array.getElem?_eq_some_getElem! _ _ below, Array.getElem?_eq_getElem below, same]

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

/-- The wrapper body survives routing and the appender keeps its name.
The latter requires only header preservation. -/
private theorem front_panicFunction_same
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (imported : HasPanicCoreImport m)
    (installed : ResidentPanicReport.installFunctions config m = .ok (p, d))
    (front : FirTalos.Linker.Front policy p s) :
    (∃ f ∈ s.functions, FirTalos.Linker.Kept FirTalos.Linker.keep ResidentPanicReport.panicFunction f) ∧
    ∃ a ∈ s.functions, a.name = ResidentPanicReport.appendName := by
  obtain ⟨imp, found⟩ := imported
  obtain ⟨valid, sig, panicMem, appendMem⟩ := installed_panic found installed
  constructor
  · have notInit : ResidentPanicReport.panicFunction.name ∉ p.initializers := by
      rw [(FirTalos.RoutedOps.installed_shape valid installed).1]
      exact panicImport_notInitializer valid found sig
    obtain ⟨routed, routing, kept⟩ := front.routed_unchanged
    have mem : ResidentPanicReport.panicFunction ∈ routed.functions := by
      unfold FirTalos.Linker.RoutedOf at routing
      cases pub : policy.publicExports with
      | none =>
        rw [pub] at routing
        subst routed
        exact panicMem
      | some names =>
        rw [pub] at routing
        exact route_keeps_nonInitializer panicMem notInit routing
    exact kept _ mem (by unfold FirTalos.Linker.TailStable; decide +kernel)
      (ResidentRelease.specializeCheckedDecrementFunction_eq _)
  · obtain ⟨routed, routing, tail, _⟩ := front
    have headers : CompiledAbi.Kept p.functions s.functions := by
      have route : CompiledAbi.Kept p.functions routed.functions := by
        cases pub : policy.publicExports with
        | none =>
          rw [pub] at routing
          subst routed
          exact .refl _
        | some names =>
          rw [pub] at routing
          exact route_kept routing
      refine route.trans (CompiledAbi.Kept.trans ?_ (sourceTailCalls_kept tail))
      unfold FirTalos.Linker.typed
      split
      · exact (CompiledAbi.Kept.map _ (ResidentCallSite.refineFunctionLocals _) fun f _ =>
          refine_header _ f).trans (.map _ _ fun f _ => ⟨rfl, rfl, rfl⟩)
      · exact CompiledAbi.Kept.map _ (ResidentCallSite.refineFunctionLocals _) fun f _ =>
          refine_header _ f
    obtain ⟨i, lt, eq⟩ := Array.getElem_of_mem appendMem
    have atIdx : p.functions[i]? = some (ResidentPanicReport.appendFunction d) := by
      rw [Array.getElem?_eq_getElem lt, eq]
    obtain ⟨a, aAt, same⟩ := headers i _ atIdx (by
      change ResidentPanicReport.appendName ≠ ResidentAllocator.rewindName
      decide_names)
    exact ⟨a, Array.mem_of_getElem? aAt, same.name⟩

private theorem panicCall_not_identity
    {out : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    {source final : Fir.Wasm.Function}
    (sourceSame : FirTalos.Linker.Kept FirTalos.Linker.keep ResidentPanicReport.panicFunction source)
    (placed : FirTalos.Linker.Placed c ρ source final)
    (finalMember : final ∈ out.functions)
    (valid : Fir.Wasm.validateModule out = .ok ())
    (empty : out.runtimeOperations = #[])
    (op : RuntimeOp)
    (known : op = .inc 1 true ∨ op = .dec 1 false none) :
    c (.runtime op) ≠ [.call (.runtime op)] := by
  intro identity
  have finalCall : CallsRuntime op final.body := by
    rw [placed.body, sourceSame.body, FirTalos.Linker.subst_keep]
    rcases known with rfl | rfl <;>
      simp [ResidentPanicReport.panicFunction, ResidentPanicReport.panicFunctionFor,
        FirTalos.Linker.subst, FirTalos.Linker.substOne,
        identity, FirTalos.Linker.regl_append, FirTalos.Linker.regl,
        FirTalos.Linker.reglOne, callsRuntime_append, CallsRuntime, CallsRuntimeOne]
  have inCollected := collectRuntimeOps_of_callsRuntime finalMember finalCall
  have inRuntime := (validateModule_runtimeOps_cover valid).1 op inCollected
  rw [empty] at inRuntime
  simp at inRuntime

/-- If the compiled module retains the wrapper, its two reference-count
operations have been replaced by calls to the resolved helpers. -/
theorem linkedPanicShape_of_compiled
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art)
    (imported : HasPanicCoreImport (BinaryNames.prepare art.source))
    (retained : HasLinkedPanicCore art.linked) :
    ∃ (c : FirTalos.Linker.Code) (ρ : Nat → Nat) (increment release : Name)
      (f : Fir.Wasm.Function),
      f ∈ art.linked.functions ∧ f.name = ResidentPanicReport.panicFunction.name ∧
      PanicCoreRun.LinkedPanicShape increment release f ∧
      Resolved Increments IsIncrement art.linked c ρ ∧
      Resolved Decrements IsDecrement art.linked c ρ ∧
      c (.runtime (.inc 1 true)) = [.call (.declaration increment)] ∧
      c (.declaration ResidentPanicReport.appendName) =
        [.call (.declaration ResidentPanicReport.appendName)] ∧
      c (.runtime (.dec 1 false none)) = [.call (.declaration release)] := by
  obtain ⟨_, success⟩ := FirTalos.Linker.compiled_link compiled
  obtain ⟨p, s, installed, front, c, ρ, codeShape, resolvedInc, resolvedDec⟩ :=
    HelperStays.link_counts rfl success
  obtain ⟨⟨source, sourceMember, sourceSame⟩, appendSource, appendMember, appendName⟩ :=
    front_panicFunction_same imported installed front
  have sourceFree : FirTalos.Linker.Free source.name := by
    rw [sourceSame.name]
    exact panicCore_free
  obtain ⟨final, finalMember, finalName⟩ := retained
  have finalSourceName : final.name = source.name := by
    exact finalName.trans sourceSame.name.symm
  obtain ⟨finalPlaced, finalPlacedMember, placed⟩ :=
    (codeShape source sourceMember sourceFree).2 ⟨final, finalMember, finalSourceName⟩
  obtain ⟨_, _, _, _, reserved⟩ := FirTalos.Linker.link_reserved rfl success
  have panicAtOutput := reserved.valid.2
  have noRuntime : art.linked.runtimeOperations = #[] := by
    simpa using (BinaryModel.compileBinaryArtifact_invariants compiled).2.1
  have incNotIdentity := panicCall_not_identity sourceSame placed finalPlacedMember
    panicAtOutput noRuntime (.inc 1 true) (Or.inl rfl)
  have decNotIdentity := panicCall_not_identity sourceSame placed finalPlacedMember
    panicAtOutput noRuntime (.dec 1 false none) (Or.inr rfl)
  obtain ⟨increment, incrementCode⟩ :=
    PanicCoreRun.incrementCall_of_resolved resolvedInc incNotIdentity
  obtain ⟨release, releaseCode⟩ :=
    PanicCoreRun.releaseCall_of_resolved resolvedDec decNotIdentity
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
