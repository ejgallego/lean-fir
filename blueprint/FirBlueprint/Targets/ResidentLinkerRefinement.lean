import FirBlueprint.Targets.NatFragmentPreservation
import FirBlueprint.Targets.ResidentLinkerRefinementPolicy
import FirBlueprint.Targets.ResidentLinkerRefinementPhysical
import FirBlueprint.Targets.NatFragmentMultiStep

/-! Host elimination for straight-line immediate Nat programs. Compilation,
symbolic linking, both adapters, and empty-environment execution are connected
by equations on the same user body. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Contracts.NatFragment

namespace FirBlueprint.Targets.NatFragment

open Resident
open private validationExternals from Fir.Validation.LCNF

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}

private theorem adaptUser (p : EntryProfile program entryName) (k : AbiKind)
    (compatible : AbiKind.tobject.leanCompatible k = true) {body : Wasm.Program}
    (layout : CodeLayout p.bindings (p.symbolic k)
      [p.left.fvarId.name, p.right.fvarId.name] [] p.code body) :
    FirTalos.function (linked p k) (user p k) =
      .ok (p.physicalFunction (body.map (replaceCall (p.symbolic k) 1))) := by
  let m := linked p k
  let f := user p k
  have add : FirTalos.callIndex? m (.declaration ``Nat.add) = some 1 := by
    simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
      show m.imports = #[] from rfl, Array.findIdx?_empty,
      show m.functions = #[user p k, addHelper] from functionRows p k,
      show #[user p k, addHelper] = #[user p k] ++ #[addHelper] from rfl,
      Array.findIdx?_append, Array.findIdx?_singleton, show (user p k).name = entryName from rfl,
      show addHelper.name = ``Nat.add from rfl]
    simp [p.distinct]
  have rows : f.params.toList ++ f.locals.toList = p.bindings := by
    simp [f, rewriteUser, EntryProfile.symbolicFunction, objectRows]
  have traverse {borrowed produced code tape}
      (h : CodeLayout p.bindings (p.symbolic k) borrowed produced code tape) :
      FirTalos.instructions m f [] ((symbolicBody code).map replaceLiteral) =
        .ok (tape.map (replaceCall (p.symbolic k) 1)) := by
    induction h with
    | ret _ lookup => simp [symbolicBody, replaceLiteral, replaceCall, FirTalos.instructions,
        FirTalos.instruction, rows, lookup, Bind.bind, Except.bind, pure, Except.pure]
    | literal value lookup imported tail ih =>
      simp [symbolicBody, value, replaceLiteral, replaceCall, FirTalos.instructions,
        FirTalos.instruction, rows, lookup, imported, runtimeImport, ih, Bind.bind,
        Except.bind, pure, Except.pure]
    | add value _ _ left right lookup imported tail ih =>
      simp [symbolicBody, value, replaceLiteral, replaceCall, FirTalos.instructions,
        FirTalos.instruction, rows, left, right, lookup, add, imported, additionImport, ih,
        Bind.bind, Except.bind, pure, Except.pure]
  have last : ∀ {borrowed produced code}, SourceCode borrowed produced code →
      ((symbolicBody code).map replaceLiteral).getLast? = some .ret := by
    intro borrowed produced code h
    induction h with
    | ret => rfl
    | literal value _ _ ih => simp [symbolicBody, value, List.getLast?_cons, ih]
    | add value _ _ _ _ ih => simp [symbolicBody, value, List.getLast?_cons, ih]
  have terminal : FirTalos.functionTerminal m f = [] := by
    unfold FirTalos.functionTerminal
    have ends : f.body.getLast? = some .ret := last p.sourceCode
    simp only [ends, ite_self]
    split <;> rfl
  have carrier : FirTalos.abiKind k = .i32 := by cases k <;> first | rfl | cases compatible
  change FirTalos.function m f = _
  simp only [FirTalos.function, show f.body = (symbolicBody p.code).map replaceLiteral from rfl,
    traverse layout, terminal, Bind.bind, Except.bind, pure, Except.pure, List.append_nil]
  simp [f, rewriteUser, EntryProfile.symbolicFunction, EntryProfile.physicalFunction,
    objectRows, List.map_map, Function.comp_def, carrier, show FirTalos.abiKind .tobject = .i32 from rfl]

private theorem adaptLinked (p : EntryProfile program entryName) (k : AbiKind)
    (compatible : AbiKind.tobject.leanCompatible k = true) {body : Wasm.Program}
    (layout : CodeLayout p.bindings (p.symbolic k)
      [p.left.fvarId.name, p.right.fvarId.name] [] p.code body) :
    ∃ target, FirTalos.adapt (linked p k) = .ok target ∧
      target.wasmModule = physicalModule p (body.map (replaceCall (p.symbolic k) 1)) := by
  let m := linked p k
  let tape := body.map (replaceCall (p.symbolic k) 1)
  have functions : m.functions.toList.mapM (FirTalos.function m) =
      .ok [p.physicalFunction tape, physicalHelper] := by
    rw [functionRows]
    simp [List.mapM_cons, adaptUser p k compatible layout, helperAdapted, m, tape,
      Bind.bind, Except.bind, pure, Except.pure]
  have first : (m.functions.findIdx? (·.name == entryName)) = some 0 := by
    rw [functionRows, show #[user p k, addHelper] = #[user p k] ++ #[addHelper] from rfl,
      Array.findIdx?_append]
    simp [show (user p k).name = entryName from rfl]
  have physical := validatePhysical p k layout
  change ∃ target, FirTalos.adapt m = .ok target ∧ target.wasmModule = physicalModule p tape
  unfold FirTalos.adapt
  have valid : validateModule m = .ok () := validated p k compatible
  simp only [valid, functions, show m.exports.toList = [entryName] from rfl,
    List.filterMap_cons, first, Option.map_some, show m.imports.size = 0 from rfl,
    Nat.zero_add, List.filterMap_nil, Bind.bind, Except.bind, pure, Except.pure]
  have actual : (physicalModule p tape).validate = .ok () := physical
  unfold physicalModule at actual
  simp only [show m.memory = none from rfl, show m.imports = #[] from rfl,
    show FirTalos.globalDecls m = [] from rfl, Option.map_none, Option.toList_none,
    Array.toList_empty, List.map_nil, List.filterMap_nil, actual]
  exact ⟨_, rfl, rfl⟩

/-- Slot zero of the host-backed function array becomes slot zero of the
import-free module. The adapter resolves each imported operation using its
original symbolic row and installs the resident addition at slot one. -/
def ReplacesImports (source : Fir.Wasm.Module) (hostMod linkedMod : Wasm.Module)
    (name : Name) : Prop :=
  ∃ f, hostMod.imports = source.imports.toList.map FirTalos.importDecl ∧
    hostMod.findExport name.toString = some source.imports.size ∧ hostMod.funcs = [f] ∧
    linkedMod.imports = [] ∧ linkedMod.findExport name.toString = some 0 ∧
    linkedMod.funcs = [{ f with body := f.body.map (replaceCall source 1) }, physicalHelper]

/-- Every admitted program compiles once, independently of its inputs.
The checked evaluation bounds every executed binding, including dead lets. -/
theorem natFragmentResidentLinkedPreservation (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ symbolic hostTarget hosts linked target,
      lowerSupported program = .ok symbolic ∧ FirTalos.adapt symbolic = .ok hostTarget ∧
      resolveHosts symbolic = .ok hosts ∧ PreservesNamedExecution program entryName hostTarget hosts ∧
      Resident.link symbolic = linked ∧
      (∀ {a b result}, evalNamed program entryName a b = some result → linkImmediate symbolic = .ok linked) ∧
      linked.imports = #[] ∧ validateModule linked = .ok () ∧
      FirTalos.adapt linked = .ok target ∧ ReplacesImports symbolic hostTarget.wasmModule
        target.wasmModule entryName ∧ target.wasmModule.imports = [] ∧
      target.wasmModule.findExport entryName.toString = some 0 ∧
      ∀ (s : Wasm.Store Host) (a b result : Nat), a ≤ maxImmediatePayload →
        b ≤ maxImmediatePayload → evalNamed program entryName a b = some result →
        (∀ runtime, ∃ final, Fir.LeanIR.Impure.ExecEvaluates validationExternals
          (Fir.LeanIR.Impure.initialState program entryName #[natAddTaggedValue a, natAddTaggedValue b] runtime)
          (FirTalos.Correctness.ReturnedObservation final (natAddTaggedValue result))) ∧
        Wasm.TerminatesWith Wasm.HostEnv.empty target.wasmModule 0 s
          [.i32 (word b), .i32 (word a)] (fun final vs => final = s ∧ vs = [.i32 (word result)]) := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨k, compat, lowered⟩ := p.lowered
  obtain ⟨old, body, original, oldEq, layout⟩ := p.adapted k compat
  obtain ⟨target, adapted, eqTarget⟩ := adaptLinked p k compat layout
  obtain ⟨sym, old', hosts, lower', _, adapt', resolved, preserves⟩ :=
    natFragmentCompilerPreservation source canonical
  rw [lowered] at lower'
  cases lower'
  rw [original] at adapt'
  cases adapt'
  refine ⟨_, old, hosts, _, target, lowered, original, resolved, preserves, rfl,
    fun ev => linkImmediate_eq p k compat ev, rfl, validated p k compat, adapted, ?_⟩
  rw [eqTarget, oldEq]
  have exported : (physicalModule p (body.map (replaceCall (p.symbolic k) 1))).findExport
      entryName.toString = some 0 := by simp [physicalModule, Wasm.Module.findExport]
  refine ⟨⟨_, rfl, ?_, rfl, rfl, exported, rfl⟩, rfl, exported, ?_⟩
  · simp [EntryProfile.physicalModule, Wasm.Module.findExport]
  · intro s a b result ha hb evaluated
    refine ⟨fun runtime => sourceResult p runtime a b result ha hb evaluated, ?_⟩
    exact terminatesWith_of_residentReplacement p layout rfl (addIndex := 1) rfl rfl s a b result evaluated

open private multiStepEntry multiStepBody a b one ab aOne total
  binding parameter plus from FirBlueprint.Targets.NatFragmentMultiStep

private theorem multiStepResult (x y : Nat) (fits : (x+y)+(x+1) ≤ maxImmediatePayload) :
    evalNamed multiStepProgram `natFragmentMultiStep x y = some ((x+y)+(x+1)) := by
  have findEntry : multiStepProgram.findDecl? `natFragmentMultiStep = some multiStepEntry := by rfl
  have oneFits : 1 ≤ maxImmediatePayload := by decide
  have abFits : x + y ≤ maxImmediatePayload := by omega
  have incFits : x + 1 ≤ maxImmediatePayload := by omega
  simp [evalNamed, findEntry, multiStepEntry, multiStepBody, evalImmediate, parameter,
    binding, plus, bindNatural, inputNaturals, a, b, one, ab, aOne, total, oneFits, abFits, incFits, fits]

open private Name.needsNoEscape Name.toStringWithSep.maybeEscape from Init.Data.ToString.Name

private theorem multiStepExportName : (`natFragmentMultiStep : Name).toString = "natFragmentMultiStep" := by
  have spell (escape : Bool) : Name.toStringWithSep "." escape `natFragmentMultiStep (fun _ => false) =
      "natFragmentMultiStep" := by
    cases escape
    · rfl
    · have good : isIdFirst "natFragmentMultiStep".front &&
          ("natFragmentMultiStep".toRawSubstring.drop 1).all isIdRest := by cbv
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp good
      change isIdFirst ("natFragmentMultiStep".front?.getD 'A') = true at first
      simp [Name.toStringWithSep, Name.toStringWithSep.maybeEscape, Name.escapePart, Name.needsNoEscape,
        show 0 < "natFragmentMultiStep".utf8ByteSize by decide, first, rest]
  exact spell _

theorem multiStepNatFragmentResidentLinked :
    ∃ symbolic linked target, lowerSupported multiStepProgram = .ok symbolic ∧
      linkImmediate symbolic = .ok linked ∧ linked.imports = #[] ∧ validateModule linked = .ok () ∧
      FirTalos.adapt linked = .ok target ∧ target.wasmModule.imports = [] ∧
      target.wasmModule.findExport "natFragmentMultiStep" = some 0 ∧
      ∀ (s : Wasm.Store Host) (a b : Nat), (a+b)+(a+1) ≤ maxImmediatePayload →
        Wasm.TerminatesWith Wasm.HostEnv.empty target.wasmModule 0 s
          [.i32 (word b), .i32 (word a)] (fun final vs =>
            final = s ∧ vs = [.i32 (UInt32.ofNat (2 * ((a+b)+(a+1)) + 1))]) := by
  obtain ⟨sym, _, _, linked, target, lowered, _, _, _, _, checkedLink, closed, valid, adapted, _, noImports,
    exported, run⟩ := natFragmentResidentLinkedPreservation multiStepSource multiStepCanonical
  refine ⟨sym, linked, target, lowered, checkedLink (multiStepResult 10 15 (by decide)), closed, valid, adapted, noImports, ?_, ?_⟩
  · simpa only [multiStepExportName] using exported
  · intro s a b fits
    simpa only [word, Nat.mul_comm ((a+b)+(a+1)) 2] using
      (run s a b _ (by omega) (by omega) (multiStepResult a b fits)).2

theorem multiStepNatFragmentResidentLinked_10_15 :
    ∃ symbolic linked target, lowerSupported multiStepProgram = .ok symbolic ∧
      linkImmediate symbolic = .ok linked ∧ linked.imports = #[] ∧ validateModule linked = .ok () ∧
      FirTalos.adapt linked = .ok target ∧ target.wasmModule.imports = [] ∧
      target.wasmModule.findExport "natFragmentMultiStep" = some 0 ∧
      ∀ s : Wasm.Store Host, Wasm.TerminatesWith Wasm.HostEnv.empty target.wasmModule 0 s
        [.i32 31, .i32 21] (fun final vs => final = s ∧ vs = [.i32 73]) := by
  obtain ⟨sym, linked, target, h₁, h₂, h₃, h₄, h₅, h₆, h₇, run⟩ := multiStepNatFragmentResidentLinked
  exact ⟨sym, linked, target, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun s => run s 10 15 (by decide)⟩

end FirBlueprint.Targets.NatFragment
