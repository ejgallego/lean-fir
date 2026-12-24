import FirTalos.HostedAdapterCoverage
import FirTalos.HostedModel
import FirTalos.ReturnShape
import FirTalos.HostedReturnInterface
import FirTalos.HostedReturnTypes
import FirTalos.HostedReturnValidator

/-!
# Whole-module coverage for direct returns

Every declaration emits exactly one function in declaration order.
The functions validate independently of their environment and remain
unchanged by the self-tail-call pass.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall
open private ScalarBody.no_runtime stable_fold externalRow no_external
  from FirTalos.HostedScalarModule

variable {mod : Spec.Module} {p : ImpureProgram}

/-- Every declaration is a direct return. The compiler's ordinary admission
checks determine which parameter and result types are supported. -/
def ReturnProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls, ∃ x, d.value = .code (.return x)

theorem ReturnProgram.scalar (fragment : ReturnProgram p) : ScalarProgram p := by
  intro d member
  obtain ⟨x, eq⟩ := fragment d member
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

private def ReturnRow (fn : Fir.Wasm.Function) : Prop :=
  (∀ m, validateFunction m fn = .ok ()) ∧ (rewriteFunction fn).1 = fn ∧
    (∀ acc, fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
    ∀ m f, function m fn = .ok f → PhysicalReturn f

private theorem ReturnProgram.rows (fragment : ReturnProgram p) (supported : WasmSupported p)
    (ds : List Spec.Decl) (included : ∀ d ∈ ds, d ∈ p.decls) :
    ∃ fs : List Fir.Wasm.Function,
      ds.filterMapM (lowerDeclWithClosureCandidates p #[] none) = .ok fs ∧
      fs.map (·.name) = ds.map (·.name) ∧ ∀ f ∈ fs, ReturnRow f := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons d ds ih =>
    have member := included d (by simp)
    obtain ⟨x, ret⟩ := fragment d member
    obtain ⟨fn, result, validates⟩ := Coverage.lowerDecl_supported_return_validated
      (cachedDeclarations := #[]) (closureCandidates? := none) supported member ret
    obtain ⟨params, body, _, compiled, name, _, _, eq⟩ :=
      Coverage.lowerDecl_return_success_fields ret result
    subst body
    obtain ⟨fs, rest, names, rows⟩ := ih fun a mem => included a (List.mem_cons_of_mem _ mem)
    refine ⟨fn :: fs, ?_, by simp [name, names], ?_⟩
    · rw [List.filterMapM_cons, result]
      simp [bind, Except.bind, rest, pure, Except.pure]
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨validates, (ScalarBody.done x).unchanged compiled,
          ScalarBody.no_runtime (.done x) compiled, translatedReturn supported member ret result⟩
      · exact rows f tail

private theorem ReturnProgram.functionTable (fragment : ReturnProgram p)
    (supported : WasmSupported p) :
    ∃ fs : Array Fir.Wasm.Function,
      p.decls.filterMapM (lowerDeclWithClosureCandidates p #[] none) = .ok fs ∧
      fs.toList.map (·.name) = p.decls.toList.map (·.name) ∧ ∀ f ∈ fs, ReturnRow f := by
  obtain ⟨fs, rows, names, valid⟩ := fragment.rows supported p.decls.toList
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

private theorem ReturnProgram.raw (fragment : ReturnProgram mod.program)
    (supported : WasmSupported mod.program) (unique : mod.program.NamesUnique) :
    ∃ fs : Array Fir.Wasm.Function,
      lower mod.program = .ok (returnTableModule fs) ∧ (fs.toList.map (·.name)).Nodup ∧
      collectRuntimeOps fs = #[] ∧ ∀ f ∈ fs, ReturnRow f := by
  obtain ⟨fs, rows, names, facts⟩ := fragment.functionTable supported
  have closed : collectRuntimeOps fs = #[] := by
    unfold collectRuntimeOps collectRuntimeOpsFrom
    dsimp only
    rw [stable_fold (step := fun acc fn => fn.body.foldl
      collectRuntimeOpsFrom.collectInstruction acc) _ (fun fn mem => (facts fn mem).2.2.1 _)]
  refine ⟨fs, ?_, ?_, closed, facts⟩
  · have empty := fragment.scalar.no_cache (mod := mod)
    have ex := no_external fragment.scalar
    unfold externalRow at ex
    unfold lower lowerWithClosureTargetFilter
    simp only [Option.map, empty, rows, closed, bind, Except.bind]
    rw [ite_eq_left (by simp)]
    erw [ex]
    rfl
  · rw [names, List.Nodup, List.pairwise_map]
    exact unique

private theorem checkedPass {fs : Array Fir.Wasm.Function}
    (checked : validateModule (returnTableModule fs) = .ok ())
    (rows : ∀ f ∈ fs, ReturnRow f) :
    ∃ result, eliminateDirectSelfCalls (returnTableModule fs) true = .ok result ∧
      result.module = returnTableModule fs := by
  have fixed : fs.map (fun fn => (rewriteFunction fn).1) = fs := by
    exact (Array.map_congr_left (g := id) fun f mem => (rows f mem).2.1).trans (Array.map_id fs)
  have body := (Coverage.tailCall_fold_function_table fs).trans fixed
  unfold eliminateDirectSelfCalls
  simp only [ite_true, checked, bind, Except.bind, pure, Except.pure]
  simp only [returnTableModule] at checked ⊢
  rw [body]
  simp [checked]

private theorem physicalTable {m : Fir.Wasm.Module} {ds : List Fir.Wasm.Function}
    {fs : List Wasm.Function} (rows : ∀ d ∈ ds, ReturnRow d)
    (translated : ds.mapM (function m) = .ok fs) :
    fs.length = ds.length ∧ ∀ f ∈ fs, PhysicalReturn f := by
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
        · exact (rows d (by simp)).2.2.2 _ _ head
        · exact good _ mem

open private returnExports from FirTalos.HostedReturnInterface

private theorem physicalModule {fs : Array Fir.Wasm.Function}
    (checked : validateModule (returnTableModule fs) = .ok ())
    (rows : ∀ f ∈ fs, ReturnRow f) :
    ∃ targets : List Wasm.Function, targets.length = fs.size ∧
      (∀ f ∈ targets, PhysicalReturn f) ∧
      (({ funcs := targets, exports := returnExports fs } : Wasm.Module).validate = .ok () →
        ∃ a, adapt (returnTableModule fs) Fir.Wasm.Symbol.spelling = .ok a) := by
  obtain ⟨targets, ok, eq⟩ := adapt_of_checked Fir.Wasm.Symbol.spelling checked
  have facts : ∀ f ∈ (returnTableModule fs).functions.toList, ReturnRow f :=
    fun f h => rows f (Array.mem_toList_iff.mp h)
  obtain ⟨len, all⟩ := physicalTable facts ok
  refine ⟨targets, by simpa [returnTableModule] using len, all, ?_⟩
  intro valid
  rw [eq]
  split
  · exact ⟨_,rfl⟩
  · rename_i message refused
    cases valid.symm.trans refused

variable {entry : Name} {decl : Spec.Decl} {entries : Array Name}

private theorem ReturnProgram.parameters (fragment : ReturnProgram p)
    (supported : WasmSupported p) (member : decl ∈ p.decls) :
    decl.params.isEmpty = false := by
  obtain ⟨x, ret⟩ := fragment _ member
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
  obtain ⟨checked, empty⟩ := accepted_start accepted
  have valid := (Spec.checkModule_sound checked).metadata decl member
  have nonempty := fragment.parameters supported member
  unfold Spec.Module.validDecl at valid
  obtain ⟨_, ret⟩ := fragment decl member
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

private theorem compiledTable {fs : Array Fir.Wasm.Function}
    (raw : lower p = .ok (returnTableModule fs))
    (checked : validateModule (returnTableModule fs) = .ok ())
    (rows : ∀ f ∈ fs, ReturnRow f) :
    lowerWithTailCalls p = .ok (returnTableModule fs) := by
  obtain ⟨result, done, same⟩ := checkedPass checked rows
  simp [lowerWithTailCalls, raw, Except.mapError, bind, Except.bind, pure, Except.pure, done, same]

open private route_empty from FirTalos.HostedScalarModule

/-- Source admission, unique names and the direct return shape suffice
for lowering and both sides of the checked tail-call pass. -/
theorem ReturnProgram.lowered (fragment : ReturnProgram mod.program)
    (supported : WasmSupported mod.program) (unique : mod.program.NamesUnique) :
    ∃ source, lower mod.program = .ok source ∧ lowerWithTailCalls mod.program = .ok source ∧
      source.initializers = #[] ∧
      ∃ a, adapt source Fir.Wasm.Symbol.spelling = .ok a := by
  obtain ⟨fs, raw, names, noCalls, rows⟩ := fragment.raw supported unique
  have checked : validateModule (returnTableModule fs) = .ok () :=
    Coverage.validateReturnTable fs names noCalls (fun f h => (rows f h).1)
  refine ⟨_, raw, compiledTable raw checked rows, rfl, ?_⟩
  obtain ⟨targets, len, good, finish⟩ := physicalModule checked rows
  apply finish
  apply validateReturns targets (returnExports fs) (checkReturnInterface fs targets len names)
  · intro f h
    obtain ⟨i, k, body, _, found, _⟩ := good f h
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
    exact ⟨i, body, lt⟩
  · intro f h
    obtain ⟨i, k, body, locals, found, res⟩ := good f h
    exact checkReturnTypes _ _ i k body locals found res

/-- The hosted backend satisfies the coverage obligation on all
direct-return modules and every admitted export set. -/
theorem ReturnProgram.covers (fragment : ReturnProgram mod.program)
    (accepted : Accepted mod entry) (supported : FirTalos.hostedBackend.Supported mod.program entries)
    (member : entry ∈ entries) :
    Nonempty (CompiledArtifact FirTalos.hostedBackend mod.program entries entry) := by
  change SupportedEntries mod.program entries at supported
  obtain ⟨source, _, compiled, empty, a, ok⟩ :=
    fragment.lowered supported.1 (Coverage.accepted_program_names_unique accepted)
  exact hostedBackend_compiles_and_resolves_of_successful_stages supported member compiled
    (route_empty empty entries) ok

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
    obtain ⟨_, ret⟩ := fragment _ present
    rw [ret] at eq
    contradiction
  · intro src admissible oracle
    exact fragment.scalar.meetsContract art accepted admissible found reg scalar services oracle

end FirTalos.HostedSteps
