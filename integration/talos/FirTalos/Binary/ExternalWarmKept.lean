module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.BinaryModel
public import FirTalos.Binary.CompiledDecode
public import FirTalos.Binary.HelperStays
public import FirTalos.Binary.SlotsKept
public import FirTalos.Binary.RuntimeLayout
import all Fir.Wasm.Emit.ResidentPanicReport

/-!
# Kept warm constants are source functions

If a compiled binary keeps a lazy constant whose name comes from an external
declaration, its closed linked module would need a function under that name.
The linker absence premise rules that out, so each kept slot is a source
function.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.Wasm Fir.Compiler.Contract Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames (reference)
open FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode
open FirTalos.Binary.HelperStays (valid_declarations)
open private buildPanicFunction_facts array_mapM_mem_of_mem from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic buildPanicFunction)

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}

private theorem initializer_import_not_panic
    (success : compileBinaryArtifact program entries = .ok art)
    (sourceValid : validateModule art.source = .ok ())
    {n : Name} {imp : Fir.Wasm.Import}
    (initMem : n ∈ art.source.initializers)
    (impMem : imp ∈ art.source.imports)
    (impDecl : imp.declaration? = some n)
    (impKey : imp.key = .external n) :
    ResidentPanicReport.isPanicImport imp = false := by
  have hCallSig := FirTalos.Renaming.signature_external sourceValid impMem impDecl
  have hValid := Fir.Wasm.lazyCacheInitializersValid_of_validateModule sourceValid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at hValid
  have hDecl := (Array.all_eq_true'.mp hValid.2) n initMem
  have hEmp : imp.signature.params = #[] := (by simpa [hCallSig] using hDecl : imp.signature.params = #[] ∧ _).1
  by_contra hPan
  have hPanTrue : ResidentPanicReport.isPanicImport imp = true := by
    cases h : ResidentPanicReport.isPanicImport imp <;> simp_all
  obtain ⟨_, link⟩ := FirTalos.Linker.compiled_link success
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨_, _⟩, hInst, _⟩ := FirTalos.Linker.bind_ok link
  unfold ResidentPanicReport.installFunctions at hInst
  obtain ⟨_, _, hInst⟩ := FirTalos.Linker.bind_ok hInst
  split at hInst
  · dsimp only at hInst
    obtain ⟨_, _, hInst⟩ := FirTalos.Linker.bind_ok hInst
    obtain ⟨_, _, hInst⟩ := FirTalos.Linker.bind_ok hInst
    obtain ⟨_, hPanOk, _⟩ := FirTalos.Linker.bind_ok hInst
    have hPrepMem : imp ∈ (BinaryNames.prepare art.source).imports := by
      rw [FirTalos.Renaming.prepare_eq, FirTalos.Renaming.renMod_eq]
      exact Array.mem_map.mpr ⟨imp, impMem, by simp [FirTalos.Renaming.renImport, impKey]⟩
    have hFiltMem : imp ∈ (BinaryNames.prepare art.source).imports.filter ResidentPanicReport.isPanicImport :=
      Array.mem_filter.mpr ⟨hPrepMem, hPanTrue⟩
    unfold installPanic at hPanOk
    have hNotEmp : ((BinaryNames.prepare art.source).imports.filter ResidentPanicReport.isPanicImport).isEmpty = false := by
      rw [Array.isEmpty_eq_false_iff_exists_mem]; exact ⟨imp, hFiltMem⟩
    simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hPanOk
    cases hMap : ((BinaryNames.prepare art.source).imports.filter ResidentPanicReport.isPanicImport).mapM buildPanicFunction with
    | error _ => rw [hMap] at hPanOk; cases hPanOk
    | ok pFns =>
      obtain ⟨_, hFwd⟩ := array_mapM_mem_of_mem hMap
      obtain ⟨f, _, hBuild⟩ := hFwd imp hFiltMem
      obtain ⟨_, _, _, _, hNonEmp, _⟩ := buildPanicFunction_facts hBuild
      simp [hEmp] at hNonEmp
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInst

/-- Every kept slot of a compiled binary is a function of its source when no
non-panic external initializer name is present in the linked function table. -/
theorem slots_defined_of_initializer_absent
    (success : compileBinaryArtifact program entries = .ok art)
    (absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → n ∈ art.source.initializers →
      ResidentPanicReport.isPanicImport i = false →
      ∀ f ∈ art.linked.functions, f.name ≠ n) :
    ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n := by
  intro n slot
  by_cases sourceFunctionName : n ∈ art.source.functions.toList.map Function.name
  · obtain ⟨f, hf, named⟩ := List.mem_map.mp sourceFunctionName
    exact ⟨f, Array.mem_toList_iff.mp hf, named⟩
  · have sourceValid : validateModule art.source = .ok () :=
      Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
        (Fir.Compiler.Contract.compileBinaryArtifact_source success)
    have declared := binarySlots_declared slot
    rw [valid_declarations sourceValid] at declared
    obtain ⟨sourceSig, sourceSignature⟩ :=
      FirTalos.Renaming.initializers_known sourceValid n declared
    simp only [Module.callSignature?] at sourceSignature
    have sourceFunctionFound : art.source.functions.find? (·.name == n) = none := by
      cases found : art.source.functions.find? (·.name == n) with
      | none => rfl
      | some f =>
        have named : f.name = n := by simpa using Array.find?_some found
        apply False.elim
        apply sourceFunctionName
        exact List.mem_map.mpr ⟨f, Array.mem_toList_iff.mpr
          (Array.mem_of_find?_eq_some found), named⟩
    have referenceIdentity : reference art.source n = n := by
      unfold reference
      have notNamed : n ∉ art.source.functions.toList.map Function.name := sourceFunctionName
      simp [notNamed]
    have linkedInitializer : n ∈ art.linked.initializers := by
      rw [← referenceIdentity]
      exact binarySlots_linked slot
    obtain ⟨rows, decoded, linkedValid⟩ := compileBinaryArtifact_decodes success
    obtain ⟨linkedSig, linkedSignature⟩ :=
      FirTalos.Renaming.initializers_known linkedValid.valid n
        (Array.mem_toList_iff.mpr linkedInitializer)
    simp only [Module.callSignature?, linkedValid.closed] at linkedSignature
    cases imported : art.source.imports.find? (·.declaration? == some n) with
    | some imp =>
      have impMem : imp ∈ art.source.imports := Array.mem_of_find?_eq_some imported
      have impDecl : imp.declaration? = some n := by simpa using Array.find?_some imported
      have impKey : imp.key = .external n := by
        cases key : imp.key with
        | runtime op => simp [Import.declaration?, key] at impDecl
        | external name =>
          have same : name = n := by simpa [Import.declaration?, key] using impDecl
          subst name
          rfl
      have impNotPanic := initializer_import_not_panic success sourceValid
        (Array.mem_toList_iff.mp declared) impMem impDecl impKey
      cases linkedFunction : art.linked.functions.find? (·.name == n) with
      | none => simp [linkedFunction] at linkedSignature
      | some f =>
        have fMem : f ∈ art.linked.functions := Array.mem_of_find?_eq_some linkedFunction
        have fName : f.name = n := by simpa using Array.find?_some linkedFunction
        exact False.elim (absent imp impMem n impKey (Array.mem_toList_iff.mp declared) impNotPanic f fMem fName)
    | none =>
      rw [imported] at sourceSignature
      rw [sourceFunctionFound] at sourceSignature
      simp at sourceSignature

theorem external_slots_defined
    (success : compileBinaryArtifact program entries = .ok art)
    (absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n →
      ResidentPanicReport.isPanicImport i = false →
      ∀ f ∈ art.linked.functions, f.name ≠ n) :
    ∀ n ∈ binarySlots art, ∃ f ∈ art.source.functions, f.name = n :=
  slots_defined_of_initializer_absent success fun i mem n key _ notPanic => absent i mem n key notPanic

end FirTalos.Linking
