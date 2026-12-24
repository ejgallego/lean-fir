import FirTalos.HostedScalarPrefix

/-!
# Import and initialization tables for scalar programs

When every declaration is a scalar literal chain, actual lowering cannot
request a runtime or external import. Tail-call rewriting keeps the import
table. Cache routing does nothing for any list of entry names.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness
open private hostedCompile_lower_and_route lower_functions_of_success
  filterMapM_source_of_mem findDecl_of_nameUnique_mem from FirTalos.HostedBackend
open private literal_compiled from Fir.Compiler.HeapLiterals
open private return_compiled from FirTalos.HostedReturn
open private routeOne from Fir.Wasm.Emit.CachedExport
open private resolveImports from FirTalos.ConcreteResolver

variable {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {body : Spec.Code} {count : Nat} {source : Fir.Wasm.Module}

/-- A structural fragment closed under arbitrary finite module composition. -/
def ScalarProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls, ∃ body n, d.value = .code body ∧ ScalarBody body n

private theorem stable_fold {α β : Type} {xs : Array α} {step : β → α → β} (s : β)
    (stable : ∀ x ∈ xs, step s x = s) : xs.foldl step s = s := by
  rw [← Array.foldl_toList]
  have keep : ∀ x ∈ xs.toList, step s x = s := by simpa using stable
  generalize xs.toList = items at keep ⊢
  induction items with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, keep x (by simp)]
    exact ih fun y h => keep y (List.mem_cons_of_mem _ h)

theorem ScalarProgram.no_cache (fragment : ScalarProgram mod.program) :
    cachedDeclarationNames mod.program = #[] := by
  have skip {code : Spec.Code} {n} (s : ScalarBody code n) :
      collectCachedCallsCode #[] code = #[] := by
    induction s with
    | done => rw [collectCachedCallsCode]
    | bind val _ _ ih =>
      rw [collectCachedCallsCode]
      simpa only [val] using ih
  unfold cachedDeclarationNames
  apply stable_fold
  intro d mem
  obtain ⟨k,n,decl,chain⟩ := fragment d mem
  simp only [decl]
  exact skip chain

private theorem ScalarBody.no_runtime (chain : ScalarBody body count)
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    (compiled : compileCode ctx body = .ok code)
    (acc : Array RuntimeOp × Std.HashSet RuntimeOp) :
    code.foldl collectRuntimeOpsFrom.collectInstruction acc = acc := by
  induction chain generalizing code with
  | done =>
    rw [return_compiled compiled]
    simp only [List.foldl_cons, List.foldl_nil, collectRuntimeOpsFrom.collectInstruction]
  | @bind d lit tail n rhs scalar _ ih =>
    obtain ⟨value,rest,head,last,rfl⟩ := compileCode_let_inv compiled
    obtain ⟨k,_,_,rfl⟩ := literal_compiled rhs head
    cases lit with
    | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
    | str s => exact False.elim (scalar ⟨_, .str s⟩)
    | _ =>
      simp only [compileLiteral, List.cons_append, List.nil_append, List.foldl_cons,
        collectRuntimeOpsFrom.collectInstruction]
      exact ih last

theorem ScalarProgram.no_runtime (fragment : ScalarProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true)
    (lowered : lower mod.program = .ok source) :
    collectRuntimeOps source.functions = #[] := by
  have rows := lower_functions_of_success lowered
  have rowsList : List.filterMapM
      (lowerDecl mod.program (cachedDeclarationNames mod.program))
      mod.program.decls.toList = .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  have stable : ∀ (acc : Array RuntimeOp × Std.HashSet RuntimeOp) (fn : Fir.Wasm.Function),
      fn ∈ source.functions → fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc := by
    intro acc fn mem
    obtain ⟨d,member,result⟩ := filterMapM_source_of_mem rowsList (Array.mem_toList_iff.mpr mem)
    have h := Array.mem_toList_iff.mp member
    obtain ⟨k,n,decl,chain⟩ := fragment d h
    have found := findDecl_of_nameUnique_mem (Spec.checkModule_sound checked).typed.names h rfl
    have unique := checkedModule_declarationParams_nodup checked found
    exact chain.no_runtime (regular_lower unique decl result).2 acc
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [stable_fold (step := fun acc fn => fn.body.foldl
    collectRuntimeOpsFrom.collectInstruction acc) _ (fun fn mem => stable _ fn mem)]

private def externalRow (d : Spec.Decl) : Except CompileError (Option Fir.Wasm.Import) := do
  match d.value with
  | .extern _ =>
    match externalImport d with
    | .ok imp => return some imp
    | .error err => throw (.abi err)
  | .code _ => pure none

private theorem no_external {p : ImpureProgram} (fragment : ScalarProgram p) :
    p.decls.filterMapM externalRow = .ok #[] := by
  have go : ∀ ds : List Spec.Decl, (∀ d ∈ ds, d ∈ p.decls) →
      ds.filterMapM externalRow = .ok [] := by
    intro ds
    induction ds with
    | nil => intro; rfl
    | cons d rest ih =>
      intro all
      have mem := all d (by simp)
      obtain ⟨k,n,decl,_⟩ := fragment d mem
      have head : externalRow d = .ok none := by simp [externalRow,decl,pure,Except.pure]
      have tail := ih fun x h => all x (List.mem_cons_of_mem _ h)
      simp [List.filterMapM_cons, head, tail, bind, Except.bind]
  have proof := go p.decls.toList (fun _ h => Array.mem_toList_iff.mp h)
  rw [← Array.toList_filterMapM] at proof
  cases result : p.decls.filterMapM externalRow with
  | error => simp [result, Functor.map, Except.map] at proof
  | ok imports =>
    simp [result, Functor.map, Except.map] at proof
    subst imports
    rfl

theorem ScalarProgram.no_imports (fragment : ScalarProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true) (lowered : lower mod.program = .ok source) :
    source.imports = #[] := by
  have rows := lower_functions_of_success lowered
  have internal := fragment.no_runtime checked lowered
  have ex := no_external fragment
  unfold externalRow at ex
  unfold lower lowerWithClosureTargetFilter at lowered
  unfold lowerDecl at rows
  simp only [Option.map, rows, internal, bind, Except.bind] at lowered
  rw [ite_eq_left (by simp)] at lowered
  erw [ex] at lowered
  simp only [pure, Except.pure, Except.ok.injEq] at lowered
  simpa using (congrArg Fir.Wasm.Module.imports lowered).symm

private theorem route_empty {src : Fir.Wasm.Module} (none : src.initializers = #[])
    (entries : Array Name) : route src entries = .ok src := by
  unfold route
  rw [← Array.foldlM_toList]
  generalize entries.toList = names
  induction names with
  | nil => rfl
  | cons name rest ih =>
    have skip : routeOne src name = .ok src := by simp [routeOne,none,pure,Except.pure]
    rw [List.foldlM_cons, skip]
    exact ih

/-- No host import or initializer can be introduced by the backend
for a successfully compiled scalar module, irrespective of its size. -/
theorem ScalarProgram.compiled
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    art.artifact.symbolic.imports = #[] ∧ art.artifact.symbolic.initializers = #[] ∧
      FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok ⟨[]⟩ := by
  obtain ⟨lowered,compiled,routed⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨raw,lowering,imports,_,initializers,_⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables compiled
  have noCache : lowered.initializers = #[] :=
    initializers.trans ((Coverage.lower_success_field_equations lowering).2.1.trans
      (fragment.no_cache (mod := mod)))
  rw [route_empty noCache] at routed
  have same := Except.ok.inj routed
  have closed : art.artifact.symbolic.imports = #[] := by
    rw [← same, imports, fragment.no_imports (accepted_start accepted).1 lowering]
  refine ⟨closed, by rw [← same, noCache], ?_⟩
  have valid := adapt_source_valid art.artifact.adaptedFromSource
  simp [FirTalos.Concrete.resolveHosts, valid, closed, resolveImports, bind, Except.bind,
    pure, Except.pure]

end FirTalos.HostedSteps
