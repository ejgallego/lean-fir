module

public import FirTalos.Binary.CompiledDecode
public import FirTalos.Binary.Transport
import all FirTalos.HostedAdapterCoverage
import all Fir.Compiler.Coverage

/-!
# Execution of the decoded module

The adapter and the encoder both run the symbolic checker to decide if a
function needs a final `unreachable`. The encoder looks names up in an index.
Both runs give the same flow, so the decoded module executes like the
translated one.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.CompiledTransport

open Fir.Wasm
open FirTalos.Binary.BinaryRoundTrip FirTalos.Binary.CompiledDecode FirTalos.Binary.Transport
open FirTalos.HostedSteps (boundOk)
open private validationContext_localKind?_eq_findLocalKind? from Fir.Compiler.Coverage
open Fir.Wasm (insertDeclarationCall)
open FirTalos.Binary.BinaryRoundTrip (encoderFunctionFlow)

/-! ## The checker depends only on its lookups -/

structure SameLookups (a b : CheckContext) : Prop where
  module : a.module = b.module
  function : a.function = b.function
  labels : a.labels = b.labels
  locals : ∀ x, a.localKind? x = b.localKind? x
  calls : ∀ t, a.callSignature? t = b.callSignature? t
  globals : a.globalKinds = b.globalKinds

theorem SameLookups.enter {a b : CheckContext} (same : SameLookups a b) (t : LabelTarget) :
    SameLookups { a with labels := t :: a.labels } { b with labels := t :: b.labels } :=
  ⟨same.module, same.function, congrArg (t :: ·) same.labels, same.locals, same.calls, same.globals⟩

mutual

theorem checkInstruction_same {a b : CheckContext} (same : SameLookups a b)
    (stack : Option OperandStack) (i : Fir.Wasm.Instruction) :
    checkInstruction a stack i = checkInstruction b stack i := by
  obtain ⟨m, f, la, ia, ls, xa⟩ := a
  obtain ⟨m', f', lb, ib, ls', xb⟩ := b
  obtain rfl : m = m' := same.module
  obtain rfl : f = f' := same.function
  obtain rfl : ls = ls' := same.labels
  cases i with
  | block label body | loop label body =>
    have inner := checkInstructions_same (same.enter ⟨label, stack⟩) stack body
    dsimp only at inner
    simp only [checkInstruction, inner]
  | ifElse yes no =>
    simp only [checkInstruction, checkInstructions_same same _ yes,
      checkInstructions_same same _ no]
  | localGet x | localGetObject x | localSet x => simp only [checkInstruction, same.locals]
  | globalGet i k | globalSet i k => simp only [checkInstruction, same.globals]
  | call t => simp only [checkInstruction, same.calls]
  | br x => simp only [checkInstruction, CheckContext.findLabel?]
  | _ =>
    first
    | (rw [checkInstruction.eq_def, checkInstruction.eq_def]; done)
    | (rw [checkInstruction.eq_def, checkInstruction.eq_def]; rfl)
termination_by sizeOf i

theorem checkInstructions_same {a b : CheckContext} (same : SameLookups a b)
    (stack : Option OperandStack) (is : List Fir.Wasm.Instruction) :
    checkInstructions a stack is = checkInstructions b stack is := by
  cases is with
  | nil => rw [checkInstructions_nil, checkInstructions_nil]
  | cons i rest =>
    simp only [checkInstructions_cons, checkInstruction_same same stack i,
      fun s => checkInstructions_same same s rest]
termination_by sizeOf is

end

private theorem insertCalls_get (fs : List Fir.Wasm.Function) (calls : Std.HashMap Lean.Name Signature)
    (n : Lean.Name) :
    (fs.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) calls).get? n =
      (calls.get? n).or ((fs.find? (·.name == n)).map Fir.Wasm.Function.signature) := by
  induction fs generalizing calls with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons, ih]
    unfold insertDeclarationCall
    by_cases same : f.name = n
    · subst n
      by_cases known : calls.contains f.name = true
      · obtain ⟨sig, found⟩ : ∃ sig, calls.get? f.name = some sig := by
          have := Std.HashMap.isSome_getElem?_eq_contains (m := calls) (a := f.name)
          exact Option.isSome_iff_exists.mp (this.trans known)
        simp only [known, ite_true, found, Option.some_or]
      · have absent : calls.get? f.name = none :=
          Std.HashMap.getElem?_eq_none_of_contains_eq_false (by simpa using known)
        simp only [known, absent]
        simp
    · by_cases known : calls.contains f.name <;>
        simp [known, same, Std.HashMap.getElem?_insert]

/-- Without imports, the index and the plain search resolve the same calls. -/
theorem indexed_same {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function} (closed : m.imports = #[])
    (valid : validateFunction m fn = .ok ()) :
    SameLookups { module := m, function := fn, locals := (fn.params ++ fn.locals).toList }
      (validationContext m.checkIndex m fn) where
  module := rfl
  function := rfl
  labels := rfl
  locals x := (validationContext_localKind?_eq_findLocalKind? m fn x
    (localNamesNodup_of_validateFunction m fn valid)).symm
  calls t := by
    cases t with
    | runtime op =>
      simp [CheckContext.callSignature?, validationContext, Module.callSignature?,
        CheckIndex.callSignature?, Module.checkIndex, closed]
    | declaration n =>
      have h := insertCalls_get m.functions.toList (Std.HashMap.emptyWithCapacity
        (m.imports.size + m.functions.size)) n
      simp only [CheckContext.callSignature?, validationContext, Module.callSignature?,
        CheckIndex.callSignature?, Module.checkIndex]
      rw [← Array.foldl_toList (xs := m.functions)]
      have empty : m.imports.foldl (init := Std.HashMap.emptyWithCapacity
          (m.imports.size + m.functions.size)) (fun calls import_ =>
            match import_.declaration? with
            | some name => insertDeclarationCall calls name import_.signature
            | none => calls) = Std.HashMap.emptyWithCapacity
              (m.imports.size + m.functions.size) := by rw [closed]; rfl
      refine Eq.trans ?_ (Eq.symm ((congrArg (fun calls => (m.functions.toList.foldl
        (fun calls f => insertDeclarationCall calls f.name f.signature) calls).get? n)
        empty).trans h))
      simp [closed]
  globals := rfl

/-! ## Function bodies -/

mutual

theorem instruction_core {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {ls : FirTalos.LabelContext}
    {i : Fir.Wasm.Instruction} {j : Wasm.Instruction}
    (ok : FirTalos.instruction m fn ls i = .ok j) : coreInstruction j = true := by
  cases i with
  | block label body | loop label body =>
    rw [FirTalos.instruction] at ok
    obtain ⟨inner, done, eq⟩ := boundOk ok
    cases eq
    rw [coreInstruction]
    exact instructions_core done
  | ifElse yes no =>
    rw [FirTalos.instruction] at ok
    obtain ⟨y, hy, next⟩ := boundOk ok
    obtain ⟨n, hn, eq⟩ := boundOk next
    cases eq
    rw [coreInstruction]
    exact Bool.and_eq_true_iff.mpr ⟨instructions_core hy, instructions_core hn⟩
  | _ =>
    rw [FirTalos.instruction] at ok
    first
    | (cases ok; rfl)
    | ((split at ok <;> cases ok); rfl)
    | (dsimp only at ok; (split at ok <;> cases ok); rfl)
termination_by sizeOf i

theorem instructions_core {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {ls : FirTalos.LabelContext}
    {is : List Fir.Wasm.Instruction} {p : Wasm.Program}
    (ok : FirTalos.instructions m fn ls is = .ok p) : coreProgram p = true := by
  cases is with
  | nil => rw [FirTalos.instructions] at ok; cases ok; rfl
  | cons i rest =>
    rw [FirTalos.instructions] at ok
    obtain ⟨j, hj, next⟩ := boundOk ok
    obtain ⟨q, hq, eq⟩ := boundOk next
    cases eq
    exact Bool.and_eq_true_iff.mpr ⟨instruction_core hj, instructions_core hq⟩
termination_by sizeOf is

end

private theorem core_append {p q : Wasm.Program} (hp : coreProgram p = true)
    (hq : coreProgram q = true) : coreProgram (p ++ q) = true := by
  induction p with
  | nil => exact hq
  | cons i p ih =>
    obtain ⟨hi, hp⟩ := Bool.and_eq_true_iff.mp hp
    exact Bool.and_eq_true_iff.mpr ⟨hi, ih hp⟩

private theorem terminal_agrees {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {flow : Flow}
    {prog : Wasm.Program} (closed : m.imports = #[]) (valid : validateFunction m fn = .ok ())
    (translated : FirTalos.instructions m fn [] fn.body = .ok prog)
    (checked : encoderFunctionFlow m m.checkIndex fn = .ok flow) :
    coreProgram (prog ++ FirTalos.functionTerminal m fn) = true ∧
    (prog ++ FirTalos.functionTerminal m fn =
        prog ++ (if flow.fallthrough.isNone then [.unreachable] else []) ∨
      ∃ pre ending, (ending = .ret ∨ ending = .unreachable) ∧
        prog ++ FirTalos.functionTerminal m fn = pre ++ [ending] ∧
        prog ++ (if flow.fallthrough.isNone then [.unreachable] else []) =
          pre ++ [ending, .unreachable]) := by
  have plain := (checkInstructions_same (indexed_same closed valid) (some []) fn.body).trans checked
  have core := instructions_core translated
  unfold FirTalos.functionTerminal
  simp only [plain]
  cases dead : flow.fallthrough.isNone with
  | false => exact ⟨by simpa using core, .inl (by simp)⟩
  | true =>
    simp only [ite_true]
    cases last : fn.body.getLast? with
    | none => exact ⟨core_append core rfl, .inl rfl⟩
    | some i =>
      obtain ⟨before, shape⟩ := List.getLast?_eq_some_iff.mp last
      rw [shape, FirTalos.Correctness.instructions_append] at translated
      obtain ⟨pre, _, next⟩ := boundOk translated
      obtain ⟨tail, tailOk, eq⟩ := boundOk next
      cases eq
      cases i with
      | ret =>
        rw [FirTalos.instructions, FirTalos.instruction, FirTalos.instructions] at tailOk
        cases tailOk
        exact ⟨by simpa using core, .inr ⟨pre, .ret, .inl rfl, by simp, by simp⟩⟩
      | unreachable =>
        rw [FirTalos.instructions, FirTalos.instruction, FirTalos.instructions] at tailOk
        cases tailOk
        exact ⟨by simpa using core, .inr ⟨pre, .unreachable, .inr rfl, by simp, by simp⟩⟩
      | br x =>
        rw [FirTalos.instructions, FirTalos.instruction] at tailOk
        cases tailOk
      | _ => exact ⟨core_append core rfl, .inl rfl⟩

/-! ## Modules -/

/-- The module that the adapter builds from the translated functions. Its
Talos validator does not have to accept it. -/
def translated (source : Fir.Wasm.Module) (rows : List Wasm.Function) : Wasm.Module where
  funcs := rows
  imports := source.imports.toList.map FirTalos.importDecl
  exports := source.exports.toList.filterMap fun name =>
    (source.functions.findIdx? (·.name == name)).map fun index =>
      { name := name.toString, funcIdx := source.imports.size + index }
  memory := source.memory.map fun memory =>
    { pagesMin := memory.pagesMin
      pagesMax := memory.pagesMax
      data := source.dataSegments.toList.map FirTalos.dataSegment }
  memoryExports := source.memory.toList.filterMap fun memory =>
    memory.exportName.map fun name => (name, 0)
  globals := FirTalos.globalDecls source

/-- If the adapter accepts the source, `translated` is its module. -/
theorem translated_of_adapt {source : Fir.Wasm.Module} {adapted : FirTalos.AdaptedModule}
    {rows : List Wasm.Function} (accepted : FirTalos.adapt source = .ok adapted)
    (rowsOk : source.functions.toList.mapM (FirTalos.function source) = .ok rows) :
    adapted.wasmModule = translated source rows := by
  obtain ⟨rows', same, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout accepted
  cases Except.ok.inj (same.symm.trans rowsOk)
  exact layout

variable {source : Fir.Wasm.Module} {bytes : ByteArray} {rows : List Wasm.Function}
  {decoded : Wasm.Module}

theorem agreement (d : Decoded source bytes rows decoded) :
    CoreModuleAgreement (translated source rows) decoded where
  imports := d.layout.imports.symm
  memory := d.layout.memory.symm
  extraMemories := d.layout.extraMemories.symm
  length := d.layout.length.symm
  rows i f at_ := by
    obtain ⟨fn, prog, flow, member, translatedBody, checked, body, decodedAt⟩ :=
      d.layout.funcs i f at_
    have valid := validateFunction_ok_of_validateModule source fn d.valid
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? member))
    obtain ⟨core, same⟩ := terminal_agrees d.closed valid translatedBody checked
    exact ⟨body ▸ core, _, decodedAt, rfl, rfl, rfl, by simpa only [body] using same⟩

/-- Both modules start in the same store. -/
theorem initialStore_eq (d : Decoded source bytes rows decoded) {α : Type} [Inhabited α] :
    (decoded.initialStore : Wasm.Store α) = (translated source rows).initialStore := by
  have globals := d.layout.globals
  simp only [Wasm.Module.initialStore, globals, d.layout.memory, d.layout.imports,
    d.layout.extraMemories, d.layout.tables, d.layout.elements, d.layout.tags,
    d.layout.length, translated]

/-- Both modules return the same result for every call, host, store and fuel. -/
theorem run_eq (d : Decoded source bytes rows decoded) {α : Type} (env : Wasm.HostEnv α)
    (fuel index : Nat) (store : Wasm.Store α) (args : List Wasm.Value) :
    Wasm.run fuel decoded index store args env =
      Wasm.run fuel (translated source rows) index store args env :=
  (run_eq_of_coreModuleAgreement (agreement d) env fuel index store args).symm

/-- A compiled binary runs like its translated linked module. Each requested
entry resolves to the function of that name, and a call of any function has
the same result in both modules. -/
theorem compileBinary_runs {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes) :
    ∃ source rows decoded, Decoded source bytes rows decoded ∧
      (∀ entry ∈ entries, ∃ i fn, source.functions[i]? = some fn ∧
        fn.name = Fir.Wasm.Symbol.binaryName entry ∧
        typedExportLookup bytes (Fir.Wasm.Symbol.binaryName entry) =
          some (i, FirTalos.symbolicFunctionAbi fn)) ∧
      (∀ (α : Type) [Inhabited α],
        (decoded.initialStore : Wasm.Store α) = (translated source rows).initialStore) ∧
      ∀ (α : Type) (env : Wasm.HostEnv α) fuel index store args,
        Wasm.run fuel decoded index store args env =
          Wasm.run fuel (translated source rows) index store args env := by
  obtain ⟨source, rows, decoded, d, resolves⟩ := entry_resolves success
  exact ⟨source, rows, decoded, d, resolves, fun _ _ => initialStore_eq d, fun _ => run_eq d⟩

end FirTalos.Binary.CompiledTransport
