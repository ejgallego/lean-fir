module

public import Fir.Compiler.GeneralCoverage
public import FirTalos.HostedAdapterCoverage
public import FirTalos.HostedModel
public import FirTalos.ReturnShape
public import FirTalos.HostedReturnInterface
public import FirTalos.HostedReturnTypes
public import FirTalos.HostedReturnValidator
import all FirTalos.HostedScalarModule
import all FirTalos.HostedReturn
import all FirTalos.ReturnShape
import all FirTalos.HostedReturnInterface

/-!
# Whole-module coverage for direct returns

Every declaration emits exactly one function in declaration order.
The functions validate independently of their environment and remain
unchanged by the self-tail-call pass.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall
open private ScalarBody.no_runtime ScalarBody.no_apply stable_fold no_external
  from FirTalos.HostedScalarModule

variable {mod : Spec.Module} {p : ImpureProgram}

/-- Every declaration is a direct return. The compiler's ordinary admission
checks determine which parameter and result types are supported. -/
def ReturnProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls, d.params.isEmpty = false ∧ ∃ x, d.value = .code (.return x)

theorem ReturnProgram.scalar (fragment : ReturnProgram p) : ScalarProgram p := by
  intro d member
  obtain ⟨_, x, eq⟩ := fragment d member
  exact ⟨_, _, eq, .done x⟩

open FirTalos.Correctness
open private return_adapted from FirTalos.HostedReturn

private def PhysicalReturn (f : Wasm.Function) : Prop :=
  ∃ (i : Nat) (k : AbiKind), f.body = [.localGet i, .ret] ∧ f.locals = [] ∧
    f.params[i]? = some (abiKind k) ∧ f.results = [abiKind k]

private theorem returnIndex {xs : LocalKinds} {x : FVarId} {k : AbiKind}
    (found : findLocalKind? xs x = some k) :
    ∃ i, findFVar? xs x = some i ∧
      (xs.map (abiKind ∘ Prod.snd))[i]? = some (abiKind k) := by
  induction xs with
  | nil => cases found
  | cons hd tl ih =>
    rcases hd with ⟨y, ty⟩
    simp only [findLocalKind?] at found
    split at found
    · rename_i eq
      cases found
      exact ⟨0, by simp [findFVar?, eq], rfl⟩
    · rename_i ne
      obtain ⟨i, atIndex, read⟩ := ih found
      exact ⟨i+1, by simp [findFVar?, ne, atIndex], read⟩

private theorem compatibleLanes {a b : AbiKind} (h : a.leanCompatible b = true) :
    abiKind a = abiKind b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem translatedReturn {d : Spec.Decl} {x : FVarId} {fn : Fir.Wasm.Function}
    (supported : WasmSupported p) (mem : d ∈ p.decls) (ret : d.value = .code (.return x))
    (lowered : lowerDeclWithClosureCandidates p #[] none d = .ok (some fn))
    (m : Fir.Wasm.Module) (f : Wasm.Function) (ok : function m fn = .ok f) : PhysicalReturn f := by
  obtain ⟨params, actual, expected, _, result, _, args, noLocals, body, outputs, compat, _⟩ :=
    Coverage.lowerDecl_supported_return_facts supported mem ret lowered
  have found : findLocalKind? params.reverse x = some actual := by
    unfold getLocal at result
    cases h : findLocalKind? params.reverse x with
    | none => simp [h] at result
    | some ty =>
      simp [h] at result
      exact congrArg some result
  obtain ⟨i, index, read⟩ := returnIndex found
  obtain ⟨arguments, locals, results⟩ := function_preserves_signature ok
  obtain ⟨program, ins, code⟩ := function_preserves_body ok
  rw [body] at ins
  have idx : findFVar? (fn.params.toList ++ fn.locals.toList) x = some i := by
    simpa [args, noLocals] using index
  have terminal : functionTerminal m fn = [] := by
    unfold functionTerminal
    simp only [body]
    split <;> simp
  refine ⟨i, actual, ?_, ?_, ?_, ?_⟩
  · rw [code, return_adapted ins idx, terminal, List.append_nil]
  · simp [locals, noLocals]
  · simpa [arguments, args] using read
  · simp [results, outputs, compatibleLanes compat]

section Tables

variable {shape : Wasm.Function → Prop}

/-- The lowering facts needed from one declaration, before assembling the
module and assigning export indices. -/
def CompilesRow (p : ImpureProgram) (shape : Wasm.Function → Prop) (d : Spec.Decl) : Prop :=
  ∃ fn, lowerDeclWithClosureCandidates p #[] none d = .ok (some fn) ∧
    (∀ m, validateFunction m fn = .ok ()) ∧
    ∀ m f, function m fn = .ok f → shape f

private def CheckedRow (shape : Wasm.Function → Prop) (fn : Fir.Wasm.Function) : Prop :=
  (∀ m, validateFunction m fn = .ok ()) ∧ (rewriteFunction fn).1 = fn ∧
    (∀ acc, fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
    Instruction.applyCountCode fn.body = 0 ∧ ∀ m f, function m fn = .ok f → shape f

private theorem ScalarProgram.checkedRows (fragment : ScalarProgram p)
    (lowerRow : ∀ d ∈ p.decls, CompilesRow p shape d)
    (ds : List Spec.Decl) (included : ∀ d ∈ ds, d ∈ p.decls) :
    ∃ fs : List Fir.Wasm.Function,
      ds.filterMapM (lowerDeclWithClosureCandidates p #[] none) = .ok fs ∧
      fs.map (·.name) = ds.map (·.name) ∧ ∀ f ∈ fs, CheckedRow shape f := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons d ds ih =>
    have member := included d (by simp)
    obtain ⟨code, _, eq, chain⟩ := fragment d member
    obtain ⟨fn, result, validates, translated⟩ := lowerRow d member
    obtain ⟨_, _, _, _, _, _, _, _, compiled, _, name, _, _, _, body⟩ :=
      Coverage.lowerDecl_code_success_fields eq result
    rw [← body] at compiled
    obtain ⟨fs, rest, names, rows⟩ := ih fun a mem => included a (List.mem_cons_of_mem _ mem)
    refine ⟨fn :: fs, ?_, by simp [name, names], ?_⟩
    · rw [List.filterMapM_cons, result]
      simp [bind, Except.bind, rest, pure, Except.pure]
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨validates, chain.unchanged compiled, ScalarBody.no_runtime chain compiled,
        ScalarBody.no_apply chain compiled, translated⟩
      · exact rows f tail

private theorem ScalarProgram.functionTable (fragment : ScalarProgram p)
    (lowerRow : ∀ d ∈ p.decls, CompilesRow p shape d) :
    ∃ fs : Array Fir.Wasm.Function,
      p.decls.filterMapM (lowerDeclWithClosureCandidates p #[] none) = .ok fs ∧
      fs.toList.map (·.name) = p.decls.toList.map (·.name) ∧ ∀ f ∈ fs, CheckedRow shape f := by
  obtain ⟨fs, rows, names, valid⟩ := fragment.checkedRows lowerRow p.decls.toList
    fun _ h => Array.mem_toList_iff.mp h
  rw [← Array.toList_filterMapM] at rows
  cases r : p.decls.filterMapM (lowerDeclWithClosureCandidates p #[] none) with
  | error => simp [r, Functor.map, Except.map] at rows
  | ok functions =>
    simp [r, Functor.map, Except.map] at rows
    subst fs
    exact ⟨functions, rfl, names, fun _ h => valid _ (Array.mem_toList_iff.mpr h)⟩

open Fir.Compiler.Coverage
open private returnTableModule from FirTalos.ReturnShape

private theorem ScalarProgram.raw (fragment : ScalarProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (noApply : ∀ d ∈ mod.program.decls, applyArity? d.name = none)
    (lowerRow : ∀ d ∈ mod.program.decls, CompilesRow mod.program shape d)
    (unique : mod.program.NamesUnique) :
    ∃ fs : Array Fir.Wasm.Function,
      lower mod.program = .ok (returnTableModule fs) ∧ (fs.toList.map (·.name)).Nodup ∧
      collectRuntimeOps fs = #[] ∧ ∀ f ∈ fs, CheckedRow shape f := by
  obtain ⟨fs, rows, names, facts⟩ := fragment.functionTable lowerRow
  have closed : collectRuntimeOps fs = #[] := by
    unfold collectRuntimeOps collectRuntimeOpsFrom
    dsimp only
    rw [stable_fold (step := fun acc fn => fn.body.foldl
      collectRuntimeOpsFrom.collectInstruction acc) _ (fun fn mem => (facts fn mem).2.2.1 _)]
  refine ⟨fs, ?_, ?_, closed, facts⟩
  · have empty := fragment.no_cache nonempty (mod := mod)
    have none_ : applyFunctions mod.program mod.program.decls fs = #[] :=
      applyFunctions_eq_empty fun fn mem => (facts fn mem).2.2.2.1
    refine lowerWithClosureTargetFilter_ok_iff.mpr
      ⟨fs, #[], by rw [empty]; exact rows, no_external fragment, noApply, ?_, ?_⟩
    · change ∀ op ∈ addDeclaredCacheOps (cachedDeclarationNames mod.program) fs
        (collectRuntimeOps (fs ++ applyFunctions mod.program mod.program.decls fs)), _
      rw [empty, addDeclaredCacheOps_empty, none_, Array.append_empty, closed]; simp
    · change _ = loweredModule mod.program fs (applyFunctions mod.program mod.program.decls fs) #[]
      rw [none_]
      simp only [loweredModule, Array.append_empty, closed, empty, addDeclaredCacheOps_empty]
      rfl
  · rw [names, List.Nodup, List.pairwise_map]
    exact unique

/-- The adapter only produces numeric value types. -/
private theorem plainTypes_of_function {m : Fir.Wasm.Module} {source : Fir.Wasm.Function}
    {f : Wasm.Function} (ok : FirTalos.function m source = .ok f) : PlainTypes f := by
  obtain ⟨params, locals, results⟩ := function_preserves_signature ok
  have plain : ∀ k : Fir.Wasm.AbiKind, (FirTalos.abiKind k).concreteTypeRef? = none := by
    intro k; cases k <;> rfl
  intro type member
  rw [params, locals, results] at member
  simp only [List.mem_append, List.mem_map] at member
  rcases member with (member | member) | member <;>
    · obtain ⟨_, _, rfl⟩ := member
      exact plain _

private theorem physicalTable {m : Fir.Wasm.Module} {ds : List Fir.Wasm.Function}
    {fs : List Wasm.Function} (rows : ∀ d ∈ ds, CheckedRow shape d)
    (translated : ds.mapM (function m) = .ok fs) :
    fs.length = ds.length ∧ ∀ f ∈ fs, shape f ∧ PlainTypes f := by
  induction ds generalizing fs with
  | nil =>
    simp [pure, Except.pure] at translated
    subst fs
    simp
  | cons d ds ih =>
    rw [List.mapM_cons] at translated
    cases head : function m d with
    | error e => simp [head, bind, Except.bind] at translated
    | ok f =>
      cases rest : ds.mapM (function m) with
      | error e => simp [head, rest, bind, Except.bind] at translated
      | ok tail =>
        simp [head, rest, bind, Except.bind, pure, Except.pure] at translated
        subst fs
        obtain ⟨len, good⟩ := ih (fun a h => rows a (List.mem_cons_of_mem _ h)) rest
        refine ⟨by simp [len], ?_⟩
        intro target h
        rcases List.mem_cons.mp h with rfl | mem
        · exact ⟨(rows d (by simp)).2.2.2.2 _ _ head, plainTypes_of_function head⟩
        · exact good _ mem

open private returnExports from FirTalos.HostedReturnInterface

private theorem physicalModule {fs : Array Fir.Wasm.Function}
    (checked : validateModule (returnTableModule fs) = .ok ())
    (rows : ∀ f ∈ fs, CheckedRow shape f) :
    ∃ targets : List Wasm.Function, targets.length = fs.size ∧
      (∀ f ∈ targets, shape f ∧ PlainTypes f) ∧
      (({ funcs := targets, exports := returnExports fs } : Wasm.Module).validate = .ok () →
        ∃ a, adapt (returnTableModule fs) Fir.Wasm.Symbol.spelling = .ok a) := by
  obtain ⟨targets, ok, eq⟩ := adapt_of_checked Fir.Wasm.Symbol.spelling checked
  have facts : ∀ f ∈ (returnTableModule fs).functions.toList, CheckedRow shape f :=
    fun f h => rows f (Array.mem_toList_iff.mp h)
  obtain ⟨len, all⟩ := physicalTable facts ok
  refine ⟨targets, by simpa [returnTableModule] using len, all, ?_⟩
  intro valid
  rw [eq]
  split
  · exact ⟨_,rfl⟩
  · rename_i message refused
    cases valid.symm.trans refused

private theorem compiledTable {fs : Array Fir.Wasm.Function}
    (raw : lower p = .ok (returnTableModule fs))
    (checked : validateModule (returnTableModule fs) = .ok ())
    (rows : ∀ f ∈ fs, CheckedRow shape f) :
    lowerWithTailCalls p = .ok (returnTableModule fs) := by
  have fixed : fs.map (fun fn => (rewriteFunction fn).1) = fs :=
    (Array.map_congr_left (g := id) fun f mem => (rows f mem).2.1).trans (Array.map_id fs)
  rw [Coverage.lowerWithTailCalls_eq_of_valid raw checked]
  simp only [returnTableModule, fixed]

/-- A row-wise lowering proof and a physical validator suffice for the
complete pipeline. A scalar body makes both tail-call rewriting and cache
routing inert. The two concrete validators still run on the emitted module. -/
theorem ScalarProgram.lowered_of_rows (fragment : ScalarProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (noApply : ∀ d ∈ mod.program.decls, applyArity? d.name = none)
    (unique : mod.program.NamesUnique)
    (lowerRow : ∀ d ∈ mod.program.decls, CompilesRow mod.program shape d)
    (validate : ∀ (fs : List Wasm.Function) (es : List Wasm.Export),
      ({ funcs := fs, exports := es } : Wasm.Module).checkInterface = .ok () →
      (∀ f ∈ fs, shape f) → (∀ f ∈ fs, PlainTypes f) →
      ({ funcs := fs, exports := es } : Wasm.Module).validate = .ok ()) :
    ∃ source, lower mod.program = .ok source ∧ lowerWithTailCalls mod.program = .ok source ∧
      source.initializers = #[] ∧ source.runtimeOperations = #[] ∧
      ∃ a, adapt source Fir.Wasm.Symbol.spelling = .ok a := by
  obtain ⟨fs, raw, names, noCalls, rows⟩ := fragment.raw nonempty noApply lowerRow unique
  have checked : validateModule (returnTableModule fs) = .ok () :=
    Coverage.validateReturnTable fs names noCalls (fun f h => (rows f h).1)
  refine ⟨_, raw, compiledTable raw checked rows, rfl, rfl, ?_⟩
  obtain ⟨targets, len, good, finish⟩ := physicalModule checked rows
  exact finish (validate targets (returnExports fs) (checkReturnInterface fs targets len names)
    (fun f h => (good f h).1) fun f h => (good f h).2)

end Tables

variable {entry : Name} {decl : Spec.Decl} {entries : Array Name}

private theorem ReturnProgram.parameters (fragment : ReturnProgram p)
    (supported : WasmSupported p) (member : decl ∈ p.decls) :
    decl.params.isEmpty = false := by
  obtain ⟨_, x, ret⟩ := fragment _ member
  obtain ⟨fn, result⟩ := Coverage.lowerDecl_supported_return_success
    (cachedDeclarations := #[]) (closureCandidates? := none) supported member ret
  obtain ⟨params, actual, args, read, _⟩ :=
    Coverage.lowerDecl_return_success_instructions ret result
  by_contra nonempty
  have empty : decl.params = #[] := by simpa using nonempty
  unfold addDeclarationParams at args
  rw [empty] at args
  change Except.ok [] = Except.ok params at args
  cases args
  cases read

/-- An accepted module has no scheduled initializers. Every direct
return requires at least one parameter. Together these facts rule
out all initializer classes for every declaration of the module. -/
theorem ReturnProgram.regular (fragment : ReturnProgram mod.program)
    (accepted : Accepted mod entry) (supported : WasmSupported mod.program)
    (member : decl ∈ mod.program.decls) : (mod.metaOf decl.name).initClass = .regular := by
  obtain ⟨checked, empty⟩ := accepted.start
  have valid := (Spec.checkModule_sound checked).metadata decl member
  have nonempty := fragment.parameters supported member
  unfold Spec.Module.validDecl at valid
  obtain ⟨_, _, ret⟩ := fragment decl member
  simp only [Id.run, empty, ret] at valid
  split at valid
  · contradiction
  split at valid
  · contradiction
  split at valid
  · contradiction
  split at valid
  · contradiction
  cases h : (mod.metaOf decl.name).initClass <;>
    simp [h, nonempty, pure] at valid ⊢
  split at valid <;> try contradiction
  split at valid <;> contradiction

/-- Source admission, unique names and the direct return shape suffice
for lowering and both sides of the checked tail-call pass. -/
theorem ReturnProgram.lowered (fragment : ReturnProgram mod.program)
    (supported : WasmSupported mod.program) (unique : mod.program.NamesUnique) :
    ∃ source, lower mod.program = .ok source ∧ lowerWithTailCalls mod.program = .ok source ∧
      source.initializers = #[] ∧ source.runtimeOperations = #[] ∧
      ∃ a, adapt source Fir.Wasm.Symbol.spelling = .ok a := by
  refine fragment.scalar.lowered_of_rows (shape := PhysicalReturn)
    (fun d h => (fragment d h).1)
    (GeneralCoverage.noApplyNameCollision_of_wasmSupported supported) unique ?_ ?_
  · intro d member
    obtain ⟨_, x, ret⟩ := fragment d member
    obtain ⟨fn, result, validates⟩ := Coverage.lowerDecl_supported_return_validated
      (cachedDeclarations := #[]) (closureCandidates? := none) supported member ret
    exact ⟨fn, result, validates, translatedReturn supported member ret result⟩
  intro fs es iface good plain
  apply validateReturns fs es iface plain
  · intro f h
    obtain ⟨i, k, body, _, found, _⟩ := good f h
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
    exact ⟨i, body, lt⟩
  · intro f h
    obtain ⟨i, k, body, locals, found, res⟩ := good f h
    exact checkReturnTypes _ _ i k body locals found res

open private route_empty from FirTalos.HostedScalarModule

/-- The hosted backend satisfies the coverage obligation on all
direct-return modules and every admitted export set. -/
theorem ReturnProgram.covers (fragment : ReturnProgram mod.program)
    (accepted : Accepted mod entry) (supported : FirTalos.hostedBackend.Supported mod.program entries)
    (member : entry ∈ entries) :
    Nonempty (CompiledArtifact FirTalos.hostedBackend mod.program entries entry) := by
  change SupportedEntries mod.program entries at supported
  obtain ⟨source, _, compiled, empty, idle, a, ok⟩ :=
    fragment.lowered supported.1 (Spec.checkModule_sound (WideCheck.wide_start accepted.1).1).typed.names
  exact hostedBackend_compiles_and_resolves_of_successful_stages supported member compiled
    (route_empty empty entries) (fun _ _ _ _ _ used => by simp [idle] at used) ok

/-- Starting at the admitted source program, obtain a *single* artifact
for the scalar entry. It satisfies the public import condition and all
fixed-artifact duties for every choice of hosted services and oracles. -/
theorem ReturnProgram.compile_meetsContract {t : ScalarType}
    (fragment : ReturnProgram mod.program) (accepted : Accepted mod entry)
    (supported : FirTalos.hostedBackend.Supported mod.program entries) (member : entry ∈ entries)
    (found : mod.program.findDecl? entry = some decl)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t)) :
    ∃ art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      ∀ services : HostServices, PublicImported mod ((hostedModel services).imports art.artifact) ∧
        ∀ src, Spec.ExternalOracle.Admissible mod src → ∀ oracle,
          MeetsContract (hostedModel services) art src oracle := by
  obtain ⟨art⟩ := fragment.covers accepted supported member
  change SupportedEntries mod.program entries at supported
  obtain ⟨d, mem, name, _⟩ := supported.2.2 entry member
  have reg := fragment.regular accepted supported.1 mem
  rw [name] at reg
  refine ⟨art, fun services => ⟨?_, ?_⟩⟩
  · intro external present attr eq
    obtain ⟨_, _, ret⟩ := fragment _ present
    rw [ret] at eq
    contradiction
  · intro src admissible oracle
    exact ImportFreeProgram.scalar_meetsContract fragment.scalar (fun d h => (fragment d h).1)
      art accepted admissible found reg scalar services oracle

end FirTalos.HostedSteps
