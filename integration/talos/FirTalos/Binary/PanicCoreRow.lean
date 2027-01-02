module

public import FirTalos.ConcreteExternalAlignment
public import FirTalos.Binary.PanicCoreSite
public import FirTalos.Binary.JointTable
public import FirTalos.Binary.ExternalWordSource
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.PanicCorePlacement
import all FirTalos.HostedGeneralExternalCall

/-! A row of the linking table for the source panic import forces a call to
the decoded reporting wrapper. The successful compiler and linker checks fix
the argument lanes, the result type, and the host selected at that slot. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Binary.CompiledTransport FirTalos.Binary.ExternalWords
open private front_panicFunction_same panicCore_free from FirTalos.Binary.PanicCorePlacement
open private externalTypes_signature_params_list resolvedExternalImportAt_in
  from FirTalos.HostedGeneralExternalCall

/-- A table hit supplies the retained call, even if other imports were pruned. -/
theorem installation_of_hit {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {code : Wasm.Program}
    (slot : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external panicFunction.name)
    (hit : (Linker.table before art.linked c ρ).code j l code) :
    ∃ idx, code = [.call idx] ∧ Nonempty (Installation art.linked (translated art.linked rows)
      (ClosureTables.ofModule hosted.symbolic) idx g) := by
  have sourceAt := slot
  rw [site.imports.same] at sourceAt
  have mem := Array.mem_of_getElem? sourceAt
  have prepared := compiled_prepared_external_lookup site.compiled mem key
  obtain ⟨f, member, same⟩ :=
    (front_panicFunction_same ⟨row, prepared⟩ site.placed.install site.placed.front).1
  have free : Linker.Free f.name := by rw [same.name]; exact panicCore_free
  have single := (site.placed.shape f member free).1
  rw [same.name] at single
  obtain ⟨idx, rowEq, called⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base sourceAt key hit single
  exact ⟨idx, rowEq, installation_of_compiled site.compiled site.bytes site.frontier
    site.imports.descriptors mem key called⟩

/-- The dispatched request and the executable host entry describe the same
special import. In particular a successful link rules out a result coercion. -/
theorem resolved_report {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l : Nat} {row : Fir.Wasm.Import} {xs : Array (Spec.Value .bits32)}
    {q : Spec.Request .bits32}
    (slot : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external panicFunction.name)
    (sent : Spec.Dispatched mod panicFunction.name xs q) :
    ∃ (decl : Spec.Decl) (op : ExternalOperation),
      mod.program.findDecl? q.name = some decl ∧ decl.value = .extern q.attr ∧
      Spec.isPanicCore q.name q.attr = true ∧ q.result = .tobject ∧
      op.name = q.name ∧ op.isPanicCore = true ∧ op.signature.params = #[.erased, .tobject, .object] ∧
      hosted.adapted.wasmModule.imports[l]? = some (importDecl row) ∧
      hosts.env.funcs[l]? = some (externalFn op .tobject) := by
  obtain ⟨qName, decl, found, ext, _, ty, _⟩ := sent
  have mem : row ∈ art.source.imports := by
    rw [← site.imports.same]
    exact Array.mem_of_getElem? slot
  have sig := signature_of_compiled site.compiled mem key
  obtain ⟨decl', _, found', _, imported⟩ :=
    sourceExternal_of_key site.program.accepted site.compiled mem key
  have declEq := Option.some.inj (found'.symm.trans found)
  subst decl'
  obtain ⟨named, metadata, signature⟩ := externalImport_metadata imported
  have name := ImportKey.external.inj (named.symm.trans key)
  rw [ext, name] at metadata
  have kinds : resultKinds decl.type = .ok #[.tobject] := by
    obtain ⟨_, _, kinds⟩ := externalTypes_signature_params_list (ps := decl.params.toList)
      (resExpr := decl.type) (isPanic := false) (sig := row.signature)
      (by simpa only [Array.toArray_toList] using signature)
    rw [sig] at kinds
    exact kinds
  have result : q.result = .tobject := by
    unfold resultKinds at kinds
    rw [abiKind?_eq_impureType_ofExpr? _ _ ty] at kinds
    cases t : q.result <;> rw [t] at kinds
    case scalar ty => cases ty <;> cases kinds
    all_goals cases kinds
  have results : row.signature.results = #[.tobject] := by rw [sig]; rfl
  obtain ⟨atImp, atHost⟩ :=
    resolvedExternalImportAt_in hosted.adaptedFromSource site.resolved slot key metadata results
  refine ⟨decl, _, by rw [qName]; exact found, ext, by rw [qName]; simp [Spec.isPanicCore, ResidentPanicReport.panicFunction, ResidentPanicReport.panicFunctionFor],
    result, ?_, ?_, ?_, atImp, atHost⟩
  · exact qName.symm
  · simp [externalOperationOfImport, Spec.isPanicCore, ResidentPanicReport.panicFunction,
      ResidentPanicReport.panicFunctionFor]
  · change row.signature.params = _
    rw [sig]
    simp [Function.signature, panicFunction, panicFunctionFor]

end FirTalos.Binary.PanicCoreService
