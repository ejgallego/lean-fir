import FirTalos.HostedCacheImage
import FirTalos.HostedCacheRouting
import Fir.Wasm.Concrete.SpecHeap

/-!
# Derive the singleton cache declaration from production lowering

For an accepted closed-lazy scalar export, lowering installs exactly its
cached-name list as initializer slots and routing preserves the exported
function's one-result signature in the public signature table.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Concrete.SpecHeap

open private hostedCompile_lower_and_route hostedLookupExport_source_fields
  adapted_export_lookup_source route_preserves_exports from FirTalos.HostedBackend
open private routeOne freshEvaluator from Fir.Wasm.Emit.CachedExport
open private scalar_row routed_rows routed_lookup routedRow from FirTalos.HostedCacheRouting
open private declarationNames_nodup from Fir.Wasm.Validate

variable {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
  {body : Spec.Code} {count : Nat} {t : ScalarType}

/-- The singleton cache contract follows from the compiler's actual route,
source entry declaration and scalar body. -/
theorem ScalarBody.singleCacheDeclaration
    (chain : ScalarBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program #[entry] entry)
    (accepted : WideAccepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (code : decl.value = .code body)
    (nullary : decl.params.isEmpty = true)
    (result : effectiveDeclarationResultKind? decl = some (scalarKind t).abiKind)
    (cachedNames : cachedDeclarationNames mod.program = #[entry]) :
    SingleCacheDeclaration art.artifact entry (scalarKind t).abiKind := by
  let hosted : HostedArtifact := art.artifact
  obtain ⟨pre, lowered, routed⟩ := hostedCompile_lower_and_route art.compiled
  have routeOnce : routeOne pre entry = .ok art.artifact.symbolic := by
    simpa [Fir.Wasm.Emit.CachedExport.route, Array.foldlM_toList,
      List.foldlM_cons, List.foldlM_nil] using routed
  obtain ⟨source, lowerSuccess, _, _, preInitializers, _, _⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables lowered
  have lowerFields := Coverage.lower_success_field_equations lowerSuccess
  have preSingle : pre.initializers = #[entry] := by
    calc
      pre.initializers = source.initializers := preInitializers
      _ = cachedDeclarationNames mod.program := lowerFields.2.1
      _ = #[entry] := cachedNames
  have initializers : art.artifact.symbolic.initializers = #[entry] := by
    calc
      art.artifact.symbolic.initializers = pre.initializers :=
        Fir.Wasm.Emit.CachedExport.routeOne_preserves_initializers
          pre entry art.artifact.symbolic routeOnce
      _ = #[entry] := preSingle
  obtain ⟨targetIndex, targetFound, _, _, _, _⟩ :=
    hostedLookupExport_source_fields art.exported
  obtain ⟨_, exported, _, _⟩ :=
    adapted_export_lookup_source art.artifact.adaptedFromSource targetFound
  have routeExports := route_preserves_exports pre #[entry] art.artifact.symbolic routed
  have preExported : entry ∈ pre.exports := by
    rw [routeExports] at exported
    exact exported
  obtain ⟨i, fn, ctx, selected, atFn, params, results, compiled⟩ :=
    scalar_row chain accepted found code nullary result lowered preExported
  obtain ⟨rows, imports⟩ :=
    routed_rows chain compiled preSingle results selected atFn routeOnce
  have lookupData := routed_lookup selected atFn rows imports
  let loader := routedRow fn entry (scalarKind t).abiKind (freshEvaluator pre entry)
  have lookup : art.artifact.symbolic.functions.findIdx? (·.name == entry) = some i := by
    simpa using lookupData.1
  have atLoader : art.artifact.symbolic.functions[i]? = some loader := by
    simpa [loader] using lookupData.2.1
  have loaderName : loader.name = entry := by
    obtain ⟨indexBound, nameEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp selected
    have fnAt : pre.functions[i] = fn :=
      Option.some.inj ((Array.getElem?_eq_getElem indexBound).symm.trans atFn)
    have fnName : fn.name = entry := by
      rw [← fnAt]
      exact beq_iff_eq.mp nameEq
    change fn.name = entry
    exact fnName
  have loaderBound : i < art.artifact.symbolic.functions.size :=
    (Array.getElem?_eq_some_iff.mp atLoader).1
  have loaderAt : art.artifact.symbolic.functions[i] = loader :=
    Option.some.inj ((Array.getElem?_eq_getElem loaderBound).symm.trans atLoader)
  have loaderMember : loader ∈ art.artifact.symbolic.functions :=
    by
      rw [← loaderAt]
      exact Array.getElem_mem loaderBound
  have valid := FirTalos.Correctness.adapt_source_valid art.artifact.adaptedFromSource
  have unique := declarationNames_nodup valid
  rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
    List.nodup_append] at unique
  have noImport : entry ∉ art.artifact.symbolic.imports.toList.filterMap (·.declaration?) := by
    intro member
    exact unique.2.2 _ member _
      (List.mem_map.mpr ⟨loader, by simpa using loaderMember, loaderName⟩) rfl
  have importFind : art.artifact.symbolic.imports.find?
      (·.declaration? == some entry) = none := by
    cases foundImport : art.artifact.symbolic.imports.find?
        (·.declaration? == some entry) with
    | none => rfl
    | some imported =>
        have matched := (Array.find?_eq_some_iff_getElem.mp foundImport).1
        have declarationName : imported.declaration? = some entry := by
          simpa using matched
        have importedMember : imported ∈ art.artifact.symbolic.imports :=
          Array.mem_of_find?_eq_some foundImport
        have nameMember : entry ∈ art.artifact.symbolic.imports.toList.filterMap
            (·.declaration?) :=
          List.mem_filterMap.mpr ⟨imported, by simpa using importedMember, declarationName⟩
        exact False.elim (noImport nameMember)
  have loaderFind : art.artifact.symbolic.functions.find? (·.name == entry) = some loader := by
    apply Array.find?_eq_some_iff_getElem.mpr
    constructor
    · simp [loaderName]
    · refine ⟨i, loaderBound, loaderAt, ?_⟩
      intro j earlier
      have noMatch := (Array.findIdx?_eq_some_iff_getElem.mp lookup).2.2 j earlier
      cases matchName : (art.artifact.symbolic.functions[j].name == entry) with
      | false => simp
      | true => exact False.elim (noMatch matchName)
  have signature :
      (hosted.symbolic.callSignature? (.declaration entry)).bind
        (·.results[0]?) = some (scalarKind t).abiKind := by
    have hostedImportFind : hosted.symbolic.imports.find?
        (·.declaration? == some entry) = none := by simpa [hosted] using importFind
    have hostedLoaderFind : hosted.symbolic.functions.find? (·.name == entry) = some loader := by
      simpa [hosted] using loaderFind
    simp [Fir.Wasm.Module.callSignature?, hostedImportFind, hostedLoaderFind,
      Fir.Wasm.Function.signature, loader, routedRow, params, results]
  simpa [SingleCacheDeclaration, hosted] using And.intro initializers signature

end FirTalos.HostedSteps
