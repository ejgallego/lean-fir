module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.ExternalWordSource
public import FirTalos.Binary.ExternalWordSignatures
public import FirTalos.HostedCacheABI
public import FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedGeneralExternalCall

/-!
# Source imports of fixed-width word primitives

Successful artifact compilation preserves the source imports. Every external
import therefore comes from a source declaration, and its ABI agrees with the
fixed-width word helper selected for that declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open FirTalos.Binary.LinkerFixedWidth

open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall

/-- `TypedWords` for one declaration. -/
def WordAt (n : Name) (d : Spec.Decl) (attr : Lean.ExternAttrData) : Prop :=
  SupportedWidth n ∧ Spec.isPanicCore n attr = false ∧ ∀ f, emittedHelper n = some f → DeclSignature d f

/-- The import of one typed declaration has the ABI of its emitted helper. -/
theorem WordAt.matchesImport {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (n : Name) (d : Spec.Decl) (attr : Lean.ExternAttrData)
    (f : Fir.Wasm.Function)
    (found : mod.program.findDecl? n = some d)
    (ext : d.value = .extern attr)
    (made : emittedHelper n = some f) (typed : WordAt n d attr) :
    FixedWidthImportMatches art.source n f := by
  intro imp impMem key
  obtain ⟨d', attr', found', ext', imported⟩ :=
    sourceExternal_of_key accepted compiled impMem key
  have declEq : d' = d := Option.some.inj (found'.symm.trans found)
  subst d'
  have attrEq : attr' = attr := by
    injection ext'.symm.trans ext with same
  have dName : d.name = n := by
    simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
  obtain ⟨full, notPanic, declarationSignature⟩ := typed
  have declarationSig := declarationSignature f made
  obtain ⟨ts, r, _row, sourceTypes, returnType⟩ := declarationSig.row full made
  have sourceKinds : d.params.toList.map
      (fun p => (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) = ts.map kind := by
    have mapped := congrArg
      (fun xs : List (Option ImpureType) => xs.map (fun x => x.bind impureTypeToAbiKind?))
      sourceTypes
    change d.params.toList.map
      (fun p => (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
        ts.map (fun t => impureTypeToAbiKind? (.scalar t))
    simpa [List.map_map, Function.comp_def] using mapped
  have helperParams : f.params.toList.map (fun p => some p.2) = ts.map kind :=
    declarationSig.1.symm.trans sourceKinds
  have resultKind : (ImpureType.ofExpr? d.type).bind impureTypeToAbiKind? = kind r := by
    rw [returnType]
    rfl
  have helperResults : f.results.toList.map some = [kind r] := by
    calc
      f.results.toList.map some = [(ImpureType.ofExpr? d.type).bind impureTypeToAbiKind?] :=
        declarationSig.2.symm
      _ = [kind r] := by simp [resultKind]
  let types : ExternalTypes := { params := d.params.map (·.type), result := d.type }
  cases signatureResult : types.signature with
  | error err =>
      simp [Fir.Wasm.externalImport, types, signatureResult] at imported
  | ok signature =>
      let metadata : ExternalTypes := { types with isPanicCore := Spec.isPanicCore d.name attr' }
      let expected : Fir.Wasm.Import := {
        key := .external d.name
        moduleName := "lean.extern"
        itemName := Fir.Wasm.Symbol.spelling d.name
        signature := signature
        externalTypes? := some metadata }
      have fieldsEq : expected = imp := by
        simpa [expected, metadata, Fir.Wasm.externalImport, types, signatureResult, ext']
          using imported
      have signatureEq : signature = imp.signature := by
        simpa using congrArg (fun i : Fir.Wasm.Import => i.signature) fieldsEq
      have metadataEq : imp.externalTypes? = some { types with
          isPanicCore := Spec.isPanicCore d.name attr' } := by
        simpa using congrArg (fun i : Fir.Wasm.Import => i.externalTypes?) fieldsEq.symm
      have panic : Spec.isPanicCore d.name attr' = false := by
        rw [dName, attrEq]
        exact notPanic
      have rowSignature :
          ({ params := d.params.toList.toArray.map (·.type), result := d.type,
              isPanicCore := Spec.isPanicCore d.name attr' } : ExternalTypes).signature =
            .ok imp.signature := by
        have initial : types.signature = .ok imp.signature :=
          signatureResult.trans (congrArg Except.ok signatureEq)
        simpa [ExternalTypes.signature, types, Array.toArray_toList] using initial
      obtain ⟨sourceParamAt, sourceParamSize, resultKinds⟩ :=
        externalTypes_signature_params_list (ps := d.params.toList)
          (resExpr := d.type) (isPanic := Spec.isPanicCore d.name attr')
          (sig := imp.signature) rowSignature
      have sourceSize : d.params.size = f.params.size := by
        have lengthEq := congrArg List.length declarationSig.1
        simpa using lengthEq
      have importSize : imp.signature.params.size = d.params.size := by
        simpa using sourceParamSize
      have paramsEq : imp.signature.params = f.params.map (·.2) := by
        apply Array.ext
        · simpa [sourceSize] using importSize
        · intro i hImport hHelper
          have hSource : i < d.params.size := by
            rw [← importSize]
            exact hImport
          have hFunction : i < f.params.size := by
            simpa using hHelper
          let p := d.params[i]
          let q := f.params[i]
          have pAt : d.params.toList[i]? = some p := by
            simp [p, Array.getElem?_eq_getElem hSource]
          have qAt : f.params.toList[i]? = some q := by
            simp [q, Array.getElem?_eq_getElem hFunction]
          have sourceAt := congrArg
            (fun xs : List (Option ImpureType) => xs[i]?) sourceTypes
          cases tAt : ts[i]? with
          | none => simp [List.getElem?_map, pAt, tAt] at sourceAt
          | some t =>
              have typeEq : ImpureType.ofExpr? p.type = some (.scalar t) := by
                have nested : some (ImpureType.ofExpr? p.type) =
                    some (some (.scalar t)) := by
                  simpa [List.getElem?_map, pAt, tAt] using sourceAt
                injection nested with typeEq
              have importedAt := sourceParamAt i p (.scalar t) pAt typeEq
              have helperAt := congrArg
                (fun xs : List (Option AbiKind) => xs[i]?) helperParams
              have scalarKind : ∃ k, kind t = some k := by
                cases t <;> exact ⟨_, rfl⟩
              obtain ⟨k, scalarKind⟩ := scalarKind
              have helperValue : q.2 = k := by
                have nested : some (some q.2) = some (some k) := by
                  simpa [List.getElem?_map, qAt, tAt, scalarKind] using helperAt
                injection nested with nested'
                injection nested' with helperValue
              have abiEq : impureTypeToAbiKind? (.scalar t) = some k := by
                simpa [kind] using scalarKind
              have importedAt' : imp.signature.params[i]? = some k := by
                simpa [abiEq] using importedAt
              have importedValue : imp.signature.params[i] = k := by
                have nested : some imp.signature.params[i] = some k := by
                  simpa only [Array.getElem?_eq_getElem hImport] using importedAt'
                exact Option.some.inj nested
              simpa [Array.getElem_map, q] using importedValue.trans helperValue.symm
      have resultKindEq := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type
        (.scalar r) returnType
      have resultKindSome : ∃ k, kind r = some k := by
        cases r <;> exact ⟨_, rfl⟩
      obtain ⟨resultAbi, resultKindSome⟩ := resultKindSome
      have resultAbiEq : impureTypeToAbiKind? (.scalar r) = some resultAbi := by
        simpa [kind] using resultKindSome
      have resultArray : Fir.Wasm.resultKinds d.type = .ok #[resultAbi] := by
        unfold Fir.Wasm.resultKinds
        rw [resultKindEq, resultAbiEq]
        rfl
      have importResults : imp.signature.results = #[resultAbi] := by
        have same := resultArray.symm.trans resultKinds
        exact (Except.ok.inj same).symm
      have helperResultArray : f.results = #[resultAbi] := by
        have helperResults' : f.results.toList.map some = [some resultAbi] := by
          simpa [resultKindSome] using helperResults
        apply Array.ext
        · have lengthEq := congrArg List.length helperResults
          simpa using lengthEq
        · intro i hFunction hSingle
          have iZero : i = 0 := by simpa using hSingle
          subst i
          have helperAt := congrArg
            (fun xs : List (Option AbiKind) => xs[0]?) helperResults'
          have helperListValue : f.results.toList[0]? = some resultAbi := by
            have nested : some (some f.results.toList[0]?) = some (some resultAbi) := by
              simpa [List.getElem?_map] using helperAt
            injection nested with nested'
            injection nested' with helperListValue
          have helperValue : f.results[0]? = some resultAbi := by
            simpa using helperListValue
          rw [Array.getElem?_eq_getElem hFunction] at helperValue
          exact Option.some.inj helperValue
      constructor
      · exact paramsEq
      constructor
      · exact importResults.trans helperResultArray.symm
      · intro importedTypes selected
        rw [metadataEq] at selected
        cases selected
        simp [panic]

/-- Accepted source typing plus successful compilation fixes every source
import's ABI to the exact emitted fixed-width word helper. -/
theorem TypedWords.matchesImport {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (typed : TypedWords mod) (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (n : Name) (d : Spec.Decl) (attr : Lean.ExternAttrData)
    (f : Fir.Wasm.Function)
    (found : mod.program.findDecl? n = some d)
    (ext : d.value = .extern attr)
    (made : emittedHelper n = some f) :
    FixedWidthImportMatches art.source n f :=
  WordAt.matchesImport accepted compiled n d attr f found ext made (typed n d found attr ext)

end FirTalos.Binary.ExternalWords
