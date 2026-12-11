import FirBlueprint.Targets.BinaryRoundTrip

/-! The dispatch and binary-format boundary for resident closure application. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.ResidentClosureDispatchBoundary

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Emit
open FirBlueprint.Targets.BinaryRoundTrip (encodeSectionFrame)

/-- At saturation the selected branch reads the original captures, supplies the
new arguments, and calls the callee by its declaration name. -/
theorem saturatedCandidate_callsDeclaration
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (callee : LCNF.Decl .impure) (paramKinds : Array AbiKind) (fixed : Nat)
    (under : fixed < paramKinds.size)
    (saturated : fixed + argumentKinds.size = paramKinds.size)
    (arguments : kindsLeanCompatible argumentKinds
      (paramKinds.extract fixed paramKinds.size) = true)
    (calleeResult : AbiKind)
    (result : effectiveDeclarationResultKind? callee = some calleeResult)
    (compatible : calleeResult.leanCompatible resultKind = true) :
    compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
        callee paramKinds fixed =
      some ([
        .localGet closureId,
        .call (.runtime (.closureMatches callee.name paramKinds.size fixed))],
        compileFixedClosureFields closureId callee paramKinds.size fixed paramKinds ++
          argumentCode ++ [.call (.declaration callee.name), .localSet declId]) := by
  simp [compileClosureCandidateAt, Nat.not_le.mpr under, saturated, arguments, result,
    compatible, Option.bind]

/-- Before saturation the selected branch appends the arguments to the
captures and requests a closure with the extended descriptor. -/
theorem underappliedCandidate_extendsCaptures
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (callee : LCNF.Decl .impure) (paramKinds : Array AbiKind) (fixed : Nat)
    (under : fixed + argumentKinds.size < paramKinds.size)
    (arguments : kindsLeanCompatible argumentKinds
      (paramKinds.extract fixed (fixed + argumentKinds.size)) = true)
    (objectResult : resultKind.isObjectLike = true) :
    compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
        callee paramKinds fixed =
      some ([
        .localGet closureId,
        .call (.runtime (.closureMatches callee.name paramKinds.size fixed))],
        compileFixedClosureFields closureId callee paramKinds.size fixed paramKinds ++
          argumentCode ++ [.call (.runtime (.partialApply callee.name paramKinds.size
            (fixed + argumentKinds.size) (paramKinds.extract 0 (fixed + argumentKinds.size))
            resultKind)), .localSet declId]) := by
  have fixedUnder : fixed < paramKinds.size := by omega
  simp [compileClosureCandidateAt, Nat.not_le.mpr fixedUnder, Nat.not_lt.mpr under.le,
    under, arguments, objectResult]

/-- Every successful production adaptation has empty Wasm table and element
spaces, independently of its symbolic closure-metadata tables. -/
theorem adapt_hasNoDispatchTable {source : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (adapted : FirTalos.adapt source = .ok target) :
    target.wasmModule.tables = [] ∧ target.wasmModule.importedTables = [] ∧
      target.wasmModule.elements = [] := by
  obtain ⟨_, _, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  rw [layout]
  exact ⟨rfl, rfl, rfl⟩

open private encodeExport buildEncodeIndex encodeFunctionBody encodeSection
  from Fir.Wasm.Emit.Binary
open private emittedChoices emittedSections frameSections
  encodeValidated_sections encodeU32_toList from FirBlueprint.Targets.BinaryRoundTrip

private theorem emittedSections_noTableOrElement (source : Fir.Wasm.Module)
    (fields : List (UInt8 × Bytes)) (emitted : emittedSections source = .ok fields) :
    ∀ field ∈ fields, field.1 ≠ 4 ∧ field.1 ≠ 9 := by
  cases h : emittedChoices source with
  | error => simp [emittedSections, h, Except.map] at emitted
  | ok choices =>
    simp only [emittedSections, h, Except.map, Except.ok.injEq] at emitted
    subst fields
    intro field mem
    obtain ⟨⟨skip, id, payload⟩, inChoices, selected⟩ := List.mem_filterMap.mp mem
    cases skip
    · simp at selected
      subst field
      change id ≠ 4 ∧ id ≠ 9
      cases hexports : source.exports.toList.mapM (encodeExport (buildEncodeIndex source)) <;>
        cases hcode : source.functions.toList.mapM
          (encodeFunctionBody source source.checkIndex (buildEncodeIndex source)) <;>
        cases hmemory : source.memory <;>
        simp [emittedChoices, hexports, hcode, hmemory, Bind.bind, Pure.pure,
          Except.bind, Except.pure] at h
      all_goals
        subst choices
        have ids := List.mem_map_of_mem (f := fun (choice : Bool × UInt8 × Bytes) => choice.2.1)
          inChoices
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ids
        rcases ids with eq | eq | eq | eq | eq | eq | eq | eq <;> rw [eq] <;> decide
    · simp at selected

private theorem frameSections_toList (fields : List (UInt8 × Bytes)) :
    (frameSections fields).toList =
      fields.foldr (fun (id, payload) rest => encodeSectionFrame id payload.toList ++ rest) [] := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    obtain ⟨id, payload⟩ := field
    simp [frameSections, encodeSection, encodeSectionFrame, encodeU32_toList, ih, List.append_assoc]

/-- Successful production encoding has no section frame for Wasm tables (4)
or element segments (9). The statement describes the bytes themselves. -/
theorem encodeValidated_hasNoDispatchTable {source : Fir.Wasm.Module} {bytes : ByteArray}
    (encoded : encodeValidated source = .ok bytes) :
    ∃ fields : List (UInt8 × Bytes),
      (∀ field ∈ fields, field.1 ≠ 4 ∧ field.1 ≠ 9) ∧
      bytes.data.toList = header.toList ++
        fields.foldr (fun (id, payload) rest => encodeSectionFrame id payload.toList ++ rest) [] := by
  rw [encodeValidated_sections] at encoded
  cases h : emittedSections source with
  | error => simp [h, Except.map] at encoded
  | ok fields =>
    simp only [h, Except.map, Except.ok.injEq] at encoded
    subst bytes
    refine ⟨fields, emittedSections_noTableOrElement source fields h, ?_⟩
    simp only [Array.toList_append, frameSections_toList]

end FirBlueprint.Targets.ResidentClosureDispatchBoundary
