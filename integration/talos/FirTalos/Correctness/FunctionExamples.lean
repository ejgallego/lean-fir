import FirTalos.Correctness.Program
import FirTalos.ConcreteRuntimeAlignment
import Fir.Wasm.Examples

namespace FirTalos.Correctness

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples

deriving instance DecidableEq for AbiKind
deriving instance DecidableEq for Wasm.Locals
deriving instance ReflBEq, LawfulBEq for ImportKey

/-- The declared `tobject` result restricts the compiler's refinement to the object family. -/
theorem effectiveTObjectResultKind_cases (decl : LCNF.Decl .impure)
    (classified : abiKind? decl.type = .ok (some .tobject)) :
    effectiveDeclarationResultKind? decl = some .tobject ∨
      effectiveDeclarationResultKind? decl = some .object ∨
      effectiveDeclarationResultKind? decl = some .tagged := by
  unfold effectiveDeclarationResultKind?
  simp only [classified, Bind.bind, Option.bind_some,
    show (AbiKind.tobject != .tobject) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  rename_i kind _
  split
  · rename_i refines
    cases kind <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | (change false = true at refines; cases refines)
  · exact Or.inl rfl

attribute [local cbv_opaque] effectiveDeclarationResultKind?

private theorem abiLiteralResultKind_cases :
    effectiveDeclarationResultKind? abiLiteralProgram.decls[0]! = some .tobject ∨
      effectiveDeclarationResultKind? abiLiteralProgram.decls[0]! = some .object ∨
      effectiveDeclarationResultKind? abiLiteralProgram.decls[0]! = some .tagged :=
  effectiveTObjectResultKind_cases abiLiteralProgram.decls[0]! abiKind?_tobject

private def literalBodyCheck : Wasm.Program → Bool
  | [.call callIndex, .localSet resultIndex, .localGet returnIndex, .ret] =>
      callIndex == 0 && resultIndex == 0 && returnIndex == 0
  | _ => false

private theorem literalBody_eq_of_check {body : Wasm.Program}
    (checked : literalBodyCheck body = true) :
    body = [.call 0, .localSet 0, .localGet 0, .ret] := by
  unfold literalBodyCheck at checked
  split at checked <;> simp_all

private def literalOperationsCheck : List HostOperation → Bool
  | [.naturalLiteral value kind] => value == 42 && kind == .tobject
  | _ => false

private theorem literalOperations_eq_of_check {operations : List HostOperation}
    (checked : literalOperationsCheck operations = true) :
    operations = [.naturalLiteral 42 .tobject] := by
  unfold literalOperationsCheck at checked
  split at checked <;> simp_all

/-- The checked symbolic module produced from W3's natural-literal program. -/
def abiLiteralSourceModule : Fir.Wasm.Module :=
  match Fir.Wasm.lowerSupported abiLiteralProgram with
  | .ok source => source
  | .error _ => default

/-- The symbolic layout shared by the closed, single-entry ABI examples. -/
def exampleSymbolicModule (result : AbiKind) (locals : Array (FVarId × AbiKind))
    (operations : Array RuntimeOp) (body : List Fir.Wasm.Instruction) : Fir.Wasm.Module :=
  { imports := operations.mapIdx runtimeImport
    functions := #[{ name := `main, params := #[], locals, results := #[result], body }]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := operations }

private def literalSymbolicModule (result : AbiKind) : Fir.Wasm.Module :=
  let operation := RuntimeOp.literal (.nat 42) .tobject
  exampleSymbolicModule result #[(x, .tobject)] #[operation]
    [.call (.runtime operation), .localSet x, .localGet x, .ret]

private theorem abiLiteralLoweredModule :
    lowerSupported abiLiteralProgram =
      .ok (literalSymbolicModule
        ((effectiveDeclarationResultKind? abiLiteralProgram.decls[0]!).getD .tobject)) := by
  rcases abiLiteralResultKind_cases with selected | selected | selected
  all_goals
    -- Validation and declaration lowering consult the same selector.
    cbv at selected ⊢
    rw [selected]
    cbv
    rw [selected]
    cbv

@[local cbv_eval] theorem abiLiteralSourceModule_eq :
    abiLiteralSourceModule = literalSymbolicModule
      ((effectiveDeclarationResultKind? abiLiteralProgram.decls[0]!).getD .tobject) := by
  simp [abiLiteralSourceModule, abiLiteralLoweredModule]

theorem abiLiteralSourceModule_lowered :
    Fir.Wasm.lowerSupported abiLiteralProgram = .ok abiLiteralSourceModule := by
  rw [abiLiteralSourceModule_eq, abiLiteralLoweredModule]

/-- The only symbolic function in the checked W3 literal module. -/
def abiLiteralSourceFunction : Fir.Wasm.Function :=
  match abiLiteralSourceModule.functions[0]? with
  | some function => function
  | none => default

theorem abiLiteralSourceFunction_found :
    abiLiteralSourceModule.functions[0]? = some abiLiteralSourceFunction := by
  have present : abiLiteralSourceModule.functions[0]?.isSome = true := by
    cbv
  cases found : abiLiteralSourceModule.functions[0]? with
  | none => simp [found] at present
  | some function => simp [abiLiteralSourceFunction, found]

/-- The exact source declaration and compiler context of the W3 fixture. -/
def abiLiteralDecl : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl x tobjectType (.lit (.nat 42))

def abiLiteralCode : Lean.Compiler.LCNF.Code .impure :=
  .let abiLiteralDecl (.return x)

def abiLiteralContext : Fir.Wasm.Context :=
  { program := abiLiteralProgram, localKinds := [(x, .tobject)] }

private def emptyAdaptedModule : AdaptedModule :=
  { wasmModule := default, sourceMap := default }

/-- The executable Talos module produced by adapting the checked W3 fixture. -/
def abiLiteralAdaptedModule : AdaptedModule :=
  match adapt abiLiteralSourceModule with
  | .ok target => target
  | .error _ => emptyAdaptedModule

/-- Escaping and printing the plain identifier `main` produce the same export name. -/
theorem exampleMainName_toString : (`main : Name).toString = "main" := by
  cbv
  split <;> cbv
  simp only [show ∀ b : Bool, Bool.rec true true b = true from by
    intro b
    cases b <;> rfl, ↓reduceIte]

attribute [local cbv_eval] exampleMainName_toString

/-- All four fixtures adapt to a single function with i32 locals and result. -/
def exampleTargetModule (locals : List Wasm.ValueType) (operations : Array RuntimeOp)
    (body : Wasm.Program) : AdaptedModule :=
  { wasmModule := {
      funcs := [{ locals, results := [.i32], body }]
      imports := (operations.mapIdx runtimeImport).toList.map importDecl
      exports := [{ name := "main", funcIdx := operations.size }] }
    sourceMap := { functionOrigins :=
      operations.map (fun op => .import (.runtime op)) ++ #[.definition `main] } }

private def literalTargetModule : AdaptedModule :=
  exampleTargetModule [.i32] #[.literal (.nat 42) .tobject]
    [.call 0, .localSet 0, .localGet 0, .ret]

private theorem abiLiteralAdapt :
    adapt abiLiteralSourceModule = .ok literalTargetModule := by
  rw [abiLiteralSourceModule_eq]
  rcases abiLiteralResultKind_cases with selected | selected | selected <;>
    rw [selected] <;> cbv

@[local cbv_eval] theorem abiLiteralAdaptedModule_eq :
    abiLiteralAdaptedModule = literalTargetModule := by
  simp [abiLiteralAdaptedModule, abiLiteralAdapt]

theorem abiLiteralAdaptedModule_adapted :
    adapt abiLiteralSourceModule = .ok abiLiteralAdaptedModule := by
  rw [abiLiteralAdaptedModule_eq, abiLiteralAdapt]

/-- Concrete whole-module layout evidence for the W3 literal fixture. -/
theorem abiLiteralAdaptedModule_layout :
    ∃ functions,
      abiLiteralSourceModule.functions.toList.mapM
          (function abiLiteralSourceModule) = .ok functions ∧
        abiLiteralAdaptedModule.wasmModule = {
          funcs := functions
          imports := abiLiteralSourceModule.imports.toList.map importDecl
          memory := abiLiteralSourceModule.memory.map fun memory =>
            { pagesMin := memory.pagesMin
              pagesMax := memory.pagesMax
              data := abiLiteralSourceModule.dataSegments.toList.map dataSegment }
          memoryExports := abiLiteralSourceModule.memory.toList.filterMap fun memory =>
            memory.exportName.map fun name => (name, 0)
          globals := globalDecls abiLiteralSourceModule
          exports := abiLiteralSourceModule.exports.toList.filterMap fun name =>
            (abiLiteralSourceModule.functions.findIdx? (·.name == name)).map
              fun index =>
                { name := name.toString
                  funcIdx := abiLiteralSourceModule.imports.size + index : Wasm.Export } } :=
  adapt_preserves_module_layout abiLiteralAdaptedModule_adapted

/-- The concrete semantic hosts resolved for the same W3 fixture. -/
def abiLiteralResolvedHosts : ResolvedHosts :=
  match resolveHosts abiLiteralSourceModule with
  | .ok resolved => resolved
  | .error _ => { operations := [] }

private theorem abiLiteralResolve :
    resolveHosts abiLiteralSourceModule = .ok { operations := [.naturalLiteral 42 .tobject] } := by
  rw [abiLiteralSourceModule_eq]
  rcases abiLiteralResultKind_cases with selected | selected | selected <;>
    rw [selected] <;> cbv

@[local cbv_eval] private theorem abiLiteralResolvedHosts_eq :
    abiLiteralResolvedHosts = { operations := [.naturalLiteral 42 .tobject] } := by
  simp [abiLiteralResolvedHosts, abiLiteralResolve]

theorem abiLiteralResolvedHosts_resolved :
    resolveHosts abiLiteralSourceModule = .ok abiLiteralResolvedHosts := by
  rw [abiLiteralResolvedHosts_eq, abiLiteralResolve]

/-- W3's literal program resolves `main` to the first defined function. -/
theorem abiLiteralMain_exported :
    abiLiteralAdaptedModule.wasmModule.findExport "main" = some 1 := by
  cbv

/-- Its only defined function occupies unified index one, after one host import. -/
def abiLiteralMainFunction : Wasm.Function :=
  match abiLiteralAdaptedModule.wasmModule.funcs[
      1 - abiLiteralAdaptedModule.wasmModule.imports.length]? with
  | some function => function
  | none => default

theorem abiLiteralMain_found :
    abiLiteralAdaptedModule.wasmModule.funcs[
        1 - abiLiteralAdaptedModule.wasmModule.imports.length]? =
      some abiLiteralMainFunction := by
  have present :
      (abiLiteralAdaptedModule.wasmModule.funcs[
        1 - abiLiteralAdaptedModule.wasmModule.imports.length]?).isSome = true := by
    cbv
  cases found : abiLiteralAdaptedModule.wasmModule.funcs[
      1 - abiLiteralAdaptedModule.wasmModule.imports.length]? with
  | none => simp [found] at present
  | some function => simp [abiLiteralMainFunction, found]

theorem abiLiteralMain_notImport :
    abiLiteralAdaptedModule.wasmModule.imports[1]? = none := by
  cbv

theorem abiLiteralMain_resultCount :
    abiLiteralMainFunction.results.length = 1 := by
  cbv

theorem abiLiteralMain_body :
    abiLiteralMainFunction.body =
      [.call 0, .localSet 0, .localGet 0, .ret] := by
  apply literalBody_eq_of_check
  cbv

/-- The single concrete runtime import used by the literal host call. -/
def abiLiteralImport : Wasm.ImportDecl :=
  abiLiteralAdaptedModule.wasmModule.imports[0]!

theorem abiLiteralImport_found :
    abiLiteralAdaptedModule.wasmModule.imports[0]? = some abiLiteralImport := by
  cbv

theorem abiLiteralHostsMatch :
    HostsMatch abiLiteralResolvedHosts abiLiteralSourceModule := by
  unfold HostsMatch
  cbv

/-- The checked whole-pipeline package for the representative literal export. -/
def abiLiteralSupportedExport :
    SupportedExport abiLiteralProgram abiLiteralContext abiLiteralCode
      abiLiteralSourceModule abiLiteralSourceFunction abiLiteralAdaptedModule
      abiLiteralResolvedHosts "main" :=
  { programSupported := by
      unfold Fir.Wasm.WasmSupported
      cbv
      rcases abiLiteralResultKind_cases with selected | selected | selected <;> cbv at selected <;>
        rw [selected] <;> decide +kernel
    contextProgram := rfl
    lowered := abiLiteralSourceModule_lowered
    sourceFunctionIndex := 0
    sourceFunctionFound := abiLiteralSourceFunction_found
    adapted := abiLiteralAdaptedModule_adapted
    hostsResolved := abiLiteralResolvedHosts_resolved
    hostsMatch := abiLiteralHostsMatch
    targetFunctionIndex := 1
    targetFunction := abiLiteralMainFunction
    exported := abiLiteralMain_exported
    notImport := abiLiteralMain_notImport
    targetFunctionFound := abiLiteralMain_found
    singleResult := abiLiteralMain_resultCount }

theorem abiLiteralHostsSatisfy :
    abiLiteralResolvedHosts.env.Satisfies abiLiteralAdaptedModule.wasmModule
      abiLiteralResolvedHosts.spec :=
  abiLiteralSupportedExport.hostsSatisfy

theorem abiLiteralResolvedHosts_operations :
    abiLiteralResolvedHosts.operations = [.naturalLiteral 42 .tobject] := by
  apply literalOperations_eq_of_check
  cbv

/-- Handle state after encoding the tagged literal into the initially empty table. -/
def abiLiteralAfterHandles : HandleTable :=
  { entries := [(1, .object (.tagged (UInt64.ofNat 42)))], next := 2 }

/-- Generated locals after storing that handle into the fixture's only slot. -/
def abiLiteralUpdatedLocals : Wasm.Locals :=
  { locals := [.i32 1] }

theorem abiLiteralInitialState_related :
    StateRelated abiLiteralSourceFunction {} []
      (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost))
      (abiLiteralMainFunction.toLocals []) := by
  unfold StateRelated
  refine ⟨rfl, rfl, rfl, handleTableInvariant_empty, ?_⟩
  intro fvar value found
  simp [lookup] at found

theorem abiLiteralEncoded :
    (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost)).host.handles.encode
      .tobject (.object (.tagged (UInt64.ofNat 42))) =
      .ok (abiLiteralAfterHandles, 1) := by
  rfl

theorem abiLiteralLocalSet :
    (abiLiteralMainFunction.toLocals []).set? 0 (.i32 1) =
      some abiLiteralUpdatedLocals := by
  cbv

theorem abiLiteralCompileDecl :
    Fir.Wasm.compileLetValue abiLiteralContext abiLiteralDecl =
      .ok [.call (.runtime (.literal (.nat 42) .tobject))] := by
  rfl

/-- Program-level W4 simulation certificate for the generated literal body. -/
theorem abiLiteralMain_simulation :
    CodeSimulation abiLiteralContext abiLiteralSourceModule
      abiLiteralSourceFunction [] abiLiteralAdaptedModule.wasmModule
      abiLiteralResolvedHosts.env {} [] abiLiteralCode
      abiLiteralMainFunction.body
      (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost))
      (abiLiteralMainFunction.toLocals []) {}
      (.object (.tagged (UInt64.ofNat 42))) .tobject := by
  have valueAdapted :
      instructions abiLiteralSourceModule abiLiteralSourceFunction []
          [.call (.runtime (.literal (.nat 42) .tobject))] =
        .ok [.call 0] := by
    have callFound :
        callIndex? abiLiteralSourceModule
          (.runtime (.literal (.nat 42) .tobject)) = some 0 := by
      cbv
    simp [instructions, instruction, callFound]
    rfl
  have step := letStepSimulates_naturalLiteral
    (context := abiLiteralContext)
    (sourceFunction := abiLiteralSourceFunction)
    (module := abiLiteralAdaptedModule.wasmModule)
    (hostEnv := abiLiteralResolvedHosts.env)
    (spec := abiLiteralResolvedHosts.spec) (id := 0) (imp := abiLiteralImport)
    (decl := abiLiteralDecl) (sourceEnv := [])
    (initial := abiLiteralAdaptedModule.wasmModule.initialStore)
    (locals := abiLiteralMainFunction.toLocals [])
    (updated := abiLiteralUpdatedLocals) (resultIndex := 0) (value := 42)
    (after := abiLiteralAfterHandles) (handle := 1)
    rfl abiLiteralInitialState_related (by cbv) (by cbv)
    abiLiteralImport_found abiLiteralHostsSatisfy (by cbv)
    (by simp [ResolvedHosts.spec, abiLiteralResolvedHosts_operations])
    (by cbv) (by cbv)
    (by simpa [literal, maxTaggedPayload] using abiLiteralEncoded)
    abiLiteralLocalSet
  rw [abiLiteralMain_body]
  apply CodeSimulation.letValue abiLiteralCompileDecl valueAdapted
    (by cbv) step
  apply CodeSimulation.ret
  · simp [Fir.Wasm.getLocal, Fir.Wasm.findLocalKind?, abiLiteralContext]
  · cbv
  · cbv
  · exact lookup_bind_self [] abiLiteralDecl.fvarId
      (.object (.tagged (UInt64.ofNat 42)))
  · simpa [abiLiteralDecl, letDecl, literal, maxTaggedPayload,
      successfulHostStore] using step.2.2.1

/-- The old local judgment is now a corollary of the program-level induction. -/
theorem abiLiteralMain_codeWP :
    CodeWP abiLiteralContext abiLiteralSourceModule abiLiteralSourceFunction []
      abiLiteralAdaptedModule.wasmModule abiLiteralResolvedHosts.env
      {} [] abiLiteralCode abiLiteralMainFunction.body
      (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost))
      (abiLiteralMainFunction.toLocals []) []
      (ReturnPost {} (.object (.tagged (UInt64.ofNat 42))) .tobject []) :=
  abiLiteralMain_simulation.toCodeWP

/-- The concrete W3 result observation is accepted by the comparison policy. -/
theorem abiLiteralObservation_related :
    compareObservations
        (ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42))))
        (.returned (.object (.tagged (UInt64.ofNat 42))) {}) =
      .related
        (ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42))))
        (.returned (.object (.tagged (UInt64.ofNat 42))) {}) := by
  simpa [ReturnedObservation] using compareObservations_returned_empty_tagged_42

/--
Representative W3 instantiation of the exported-function bridge. All lowering,
adaptation, host-resolution, export-index, signature, and observation-policy
facts are discharged for `abiLiteralProgram`; the remaining premise is exactly
its local `CodeWP` body proof.
-/
theorem abiLiteralMain_export_correct_of_codeWP
    (correct :
      CodeWP abiLiteralContext abiLiteralSourceModule abiLiteralSourceFunction []
        abiLiteralAdaptedModule.wasmModule abiLiteralResolvedHosts.env
        {} [] abiLiteralCode abiLiteralMainFunction.body
        (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost))
        (abiLiteralMainFunction.toLocals []) []
        (ReturnPost {} (.object (.tagged (UInt64.ofNat 42))) .tobject [])) :
    ExportTerminatesWith abiLiteralResolvedHosts.env
      abiLiteralAdaptedModule.wasmModule "main"
      (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost)) []
      (RelatedPost #[.tobject]
        (ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42))))) := by
  exact abiLiteralSupportedExport.terminatesWithRelated_of_return
    abiLiteralObservation_related correct

/--
End-to-end W3/W4 theorem for the generated natural-literal fixture: invoking
the actual adapted `main` export terminates and returns an observation related
to source evaluation of `abiLiteralProgram`.
-/
theorem abiLiteralMain_export_correct :
    ExportTerminatesWith abiLiteralResolvedHosts.env
      abiLiteralAdaptedModule.wasmModule "main"
      (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost)) []
      (RelatedPost #[.tobject]
        (ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42))))) :=
  (abiLiteralSupportedExport.correct_of_simulation
    abiLiteralObservation_related abiLiteralMain_simulation rfl).2

/-- The same generic proof certifies successful source evaluation. -/
theorem abiLiteralMain_source_evaluates :
    CodeEvaluates abiLiteralContext {} [] abiLiteralCode {}
      (.object (.tagged (UInt64.ofNat 42))) :=
  (abiLiteralSupportedExport.correct_of_simulation
    abiLiteralObservation_related abiLiteralMain_simulation rfl).1

/-- Executable-source and exported-target correctness from one certificate. -/
theorem abiLiteralMain_exec_correct (externals : ExternalImpl) :
    ExecEvaluates externals
        (sourceCodeState abiLiteralContext {} [] abiLiteralCode)
        (ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42)))) ∧
      ExportTerminatesWith abiLiteralResolvedHosts.env
        abiLiteralAdaptedModule.wasmModule "main"
        (abiLiteralAdaptedModule.wasmModule.initialStore (α := RuntimeHost)) []
        (RelatedPost #[.tobject]
          (ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42))))) :=
  abiLiteralSupportedExport.execCorrect_of_simulation
    abiLiteralObservation_related abiLiteralMain_simulation rfl externals

end FirTalos.Correctness
