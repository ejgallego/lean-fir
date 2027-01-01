module

public import FirTalos.HostedScalarPrefix
import all Fir.Wasm.Emit.CachedExport
import all FirTalos.HostedBackend
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedReturn

/-!
# Import and initialization tables for scalar programs

The module proofs use the import and cache behavior of each declaration.
Scalar literal chains satisfy these obligations, as do simple branches on
scalar parameters. Tail-call rewriting keeps the import table. Cache routing
does nothing for any list of entry names.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness
open private hostedCompile_lower_and_route findDecl_of_nameUnique_mem from FirTalos.HostedBackend
open private literal_compiled from Fir.Compiler.HeapLiterals
open private return_compiled from FirTalos.HostedReturn
open Fir.Wasm.Emit.CachedExport (routeOne)
open private singletonResult? from Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete (resolveImports)

variable {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {body : Spec.Code} {count : Nat} {source : Fir.Wasm.Module}

/-- A structural fragment closed under arbitrary finite module composition,
covering scalar literal chains of any arity (including nullary constants). -/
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

private theorem ScalarBody.no_apply (chain : ScalarBody body count)
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    (compiled : compileCode ctx body = .ok code) :
    Instruction.applyCountCode code = 0 := by
  induction chain generalizing code with
  | done => rw [return_compiled compiled]; rfl
  | @bind d lit tail n rhs scalar _ ih =>
    obtain ⟨value,rest,head,last,rfl⟩ := compileCode_let_inv compiled
    obtain ⟨k,_,_,rfl⟩ := literal_compiled rhs head
    have tail := ih last
    cases lit <;> simpa [compileLiteral, Instruction.applyCountCode, Instruction.applyCount] using tail

/-- Sufficient row information for an empty host environment. Each
declaration is internal, parameterized (not a cached nullary constant),
contributes no cached names, and emits no runtime operation and no call of
an apply function when lowered in any surrounding module. -/
def ImportFreeDecl (d : Spec.Decl) : Prop :=
  d.params.isEmpty = false ∧
  ∃ code, d.value = .code code ∧ collectCachedCallsCode #[] code = #[] ∧
    ∀ (m : Spec.Module) fn, (d.params.toList.map fun p => p.fvarId.name).Nodup →
      lowerDecl m.program (cachedDeclarationNames m.program) d = .ok (some fn) →
      (∀ acc, fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
        Instruction.applyCountCode fn.body = 0

def ImportFreeProgram (program : ImpureProgram) : Prop :=
  ∀ d ∈ program.decls, ImportFreeDecl d

theorem ScalarBody.importFree {d : Spec.Decl}
    (nonempty : d.params.isEmpty = false)
    (chain : ScalarBody body count) (decl : d.value = .code body) :
    ImportFreeDecl d := by
  have skip {code : Spec.Code} {n} (s : ScalarBody code n) :
      collectCachedCallsCode #[] code = #[] := by
    induction s with
    | done => rw [collectCachedCallsCode]
    | bind val _ _ ih =>
      rw [collectCachedCallsCode]
      simpa only [val] using ih
  refine ⟨nonempty, _, decl, skip chain, ?_⟩
  intro m fn unique result
  have compiled := (regular_lower (mod := m) unique decl result).2
  exact ⟨chain.no_runtime compiled, chain.no_apply compiled⟩

theorem ScalarProgram.importFree {program : ImpureProgram} (fragment : ScalarProgram program)
    (nonempty : ∀ d ∈ program.decls, d.params.isEmpty = false) :
    ImportFreeProgram program := by
  intro d member
  obtain ⟨_, _, decl, chain⟩ := fragment d member
  exact chain.importFree (nonempty d member) decl

theorem ImportFreeProgram.no_cache (fragment : ImportFreeProgram mod.program) :
    cachedDeclarationNames mod.program = #[] := by
  have hFirst : mod.program.decls.foldl (fun names decl =>
      match decl.value with
      | .code code => collectCachedCallsCode names code
      | .extern _ => names) #[] = #[] := by
    apply stable_fold
    intro d mem
    obtain ⟨_, k, decl, free, _⟩ := fragment d mem
    simp only [decl]
    exact free
  have hEq : cachedDeclarationNames mod.program =
      mod.program.decls.foldl (fun names decl =>
        if isCachedConstantDecl decl then addUniqueName names decl.name else names)
      (mod.program.decls.foldl (fun names decl =>
        match decl.value with
        | .code code => collectCachedCallsCode names code
        | .extern _ => names) #[]) := rfl
  rw [hEq, hFirst]
  apply stable_fold
  intro d mem
  obtain ⟨nonempty, _, decl, _, _⟩ := fragment d mem
  simp [isCachedConstantDecl, decl, nonempty]

theorem ScalarProgram.no_cache (fragment : ScalarProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false) :
    cachedDeclarationNames mod.program = #[] :=
  (fragment.importFree nonempty).no_cache (mod := mod)

/-- Every function of the module is the lowering of a declaration. -/
theorem ImportFreeProgram.rows (fragment : ImportFreeProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true)
    (lowered : lower mod.program = .ok source) :
    mod.program.decls.filterMapM (lowerDecl mod.program (cachedDeclarationNames mod.program)) =
        .ok source.functions ∧
      ∀ fn ∈ source.functions,
        (∀ acc, fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
          Instruction.applyCountCode fn.body = 0 := by
  obtain ⟨declared, rows, functions⟩ := Coverage.lower_success_function_rows lowered
  have row : ∀ fn ∈ declared,
      (∀ acc, fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
        Instruction.applyCountCode fn.body = 0 := by
    intro fn mem
    obtain ⟨d,h,result⟩ := Coverage.filterMapM_source_of_mem rows mem
    obtain ⟨_, _, _, _, stableRow⟩ := fragment d h
    have found := findDecl_of_nameUnique_mem (Spec.checkModule_sound checked).typed.names h rfl
    exact stableRow mod fn (checkedModule_declarationParams_nodup checked found) result
  rw [applyFunctions_eq_empty fun fn mem => (row fn mem).2, Array.append_empty] at functions
  rw [functions]
  exact ⟨rows, row⟩

theorem ImportFreeProgram.no_runtime (fragment : ImportFreeProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true)
    (lowered : lower mod.program = .ok source) :
    collectRuntimeOps source.functions = #[] := by
  have stable := fun acc (fn : Fir.Wasm.Function) mem =>
    ((fragment.rows checked lowered).2 fn mem).1 acc
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [stable_fold (step := fun acc fn => fn.body.foldl
    collectRuntimeOpsFrom.collectInstruction acc) _ (fun fn mem => stable _ fn mem)]

private theorem no_external_of_importFree {p : ImpureProgram} (fragment : ImportFreeProgram p) :
    p.decls.filterMapM externalDeclarationRow = .ok #[] := by
  have go : ∀ ds : List Spec.Decl, (∀ d ∈ ds, d ∈ p.decls) →
      ds.filterMapM externalDeclarationRow = .ok [] := by
    intro ds
    induction ds with
    | nil => intro; rfl
    | cons d rest ih =>
      intro all
      have mem := all d (by simp)
      obtain ⟨_, k, decl, _⟩ := fragment d mem
      have head : externalDeclarationRow d = .ok none := by simp [externalDeclarationRow,decl,pure,Except.pure]
      have tail := ih fun x h => all x (List.mem_cons_of_mem _ h)
      simp [List.filterMapM_cons, head, tail, bind, Except.bind]
  have proof := go p.decls.toList (fun _ h => Array.mem_toList_iff.mp h)
  rw [← Array.toList_filterMapM] at proof
  cases result : p.decls.filterMapM externalDeclarationRow with
  | error => simp [result, Functor.map, Except.map] at proof
  | ok imports =>
    simp [result, Functor.map, Except.map] at proof
    subst imports
    rfl

private theorem no_external {p : ImpureProgram} (fragment : ScalarProgram p) :
    p.decls.filterMapM externalDeclarationRow = .ok #[] := by
  have go : ∀ ds : List Spec.Decl, (∀ d ∈ ds, d ∈ p.decls) →
      ds.filterMapM externalDeclarationRow = .ok [] := by
    intro ds
    induction ds with
    | nil => intro; rfl
    | cons d rest ih =>
      intro all
      have mem := all d (by simp)
      obtain ⟨_, _, decl, _⟩ := fragment d mem
      have head : externalDeclarationRow d = .ok none := by simp [externalDeclarationRow, decl, pure, Except.pure]
      have tail := ih fun x h => all x (List.mem_cons_of_mem _ h)
      simp [List.filterMapM_cons, head, tail, bind, Except.bind]
  have proof := go p.decls.toList (fun _ h => Array.mem_toList_iff.mp h)
  rw [← Array.toList_filterMapM] at proof
  cases result : p.decls.filterMapM externalDeclarationRow with
  | error => simp [result, Functor.map, Except.map] at proof
  | ok imports =>
    simp [result, Functor.map, Except.map] at proof
    subst imports
    rfl

theorem ImportFreeProgram.no_imports (fragment : ImportFreeProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true) (lowered : lower mod.program = .ok source) :
    source.imports = #[] := by
  have internal := fragment.no_runtime checked lowered
  have noCache := fragment.no_cache (mod := mod)
  obtain ⟨declared, externals, _, rows, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp lowered
  rw [no_external_of_importFree fragment] at rows
  cases rows
  change (addDeclaredCacheOps (cachedDeclarationNames mod.program) declared (collectRuntimeOps _)).mapIdx runtimeImport ++ #[] = #[]
  change collectRuntimeOps (declared ++ applyFunctions mod.program mod.program.decls declared) = #[] at internal
  have same : applyFunctions mod.program (Option.getD (Option.map (fun names : Array Name =>
      mod.program.decls.filter fun target => names.contains target.name) none) mod.program.decls) declared =
      applyFunctions mod.program mod.program.decls declared := rfl
  rw [noCache, addDeclaredCacheOps_empty, same, internal]
  rfl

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
for a module with import-free rows, irrespective of its size. -/
theorem ImportFreeProgram.compiled
    (fragment : ImportFreeProgram mod.program)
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
    rw [← same, imports, fragment.no_imports accepted.start.1 lowering]
  refine ⟨closed, by rw [← same, noCache], ?_⟩
  have valid := adapt_source_valid art.artifact.adaptedFromSource
  simp [FirTalos.Concrete.resolveHosts, FirTalos.Concrete.resolveHostsIn, valid, closed, resolveImports, bind, Except.bind,
    pure, Except.pure]

theorem ScalarProgram.rows (fragment : ScalarProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true)
    (lowered : lower mod.program = .ok source) :
    mod.program.decls.filterMapM (lowerDecl mod.program (cachedDeclarationNames mod.program)) =
        .ok source.functions ∧
      ∀ fn ∈ source.functions,
        (∀ acc, fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
          Instruction.applyCountCode fn.body = 0 := by
  obtain ⟨declared, rows, functions⟩ := Coverage.lower_success_function_rows lowered
  have row : ∀ fn ∈ declared,
      (∀ acc, fn.body.foldl collectRuntimeOpsFrom.collectInstruction acc = acc) ∧
        Instruction.applyCountCode fn.body = 0 := by
    intro fn mem
    obtain ⟨d, h, result⟩ := Coverage.filterMapM_source_of_mem rows mem
    obtain ⟨_, _, decl, chain⟩ := fragment d h
    have found := findDecl_of_nameUnique_mem (Spec.checkModule_sound checked).typed.names h rfl
    have compiled := (regular_lower (mod := mod) (checkedModule_declarationParams_nodup checked found) decl result).2
    exact ⟨chain.no_runtime compiled, chain.no_apply compiled⟩
  rw [applyFunctions_eq_empty fun fn mem => (row fn mem).2, Array.append_empty] at functions
  rw [functions]
  exact ⟨rows, row⟩

theorem ScalarProgram.no_runtime (fragment : ScalarProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true)
    (lowered : lower mod.program = .ok source) :
    collectRuntimeOps source.functions = #[] := by
  have stable := fun acc (fn : Fir.Wasm.Function) mem =>
    ((fragment.rows checked lowered).2 fn mem).1 acc
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [stable_fold (step := fun acc fn => fn.body.foldl
    collectRuntimeOpsFrom.collectInstruction acc) _ (fun fn mem => stable _ fn mem)]

theorem ScalarProgram.no_imports (fragment : ScalarProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (checked : Spec.checkModule .bits32 mod = true) (lowered : lower mod.program = .ok source) :
    source.imports = #[] :=
  (fragment.importFree nonempty).no_imports checked lowered

private theorem addUnique_preserves_cacheSet {ops : Array RuntimeOp} {op : RuntimeOp}
    (hOps : ∀ x ∈ ops, ∃ name kind, x = .cacheSet name kind)
    (hNew : ∃ name kind, op = .cacheSet name kind) :
    ∀ x ∈ addUnique ops op, ∃ name kind, x = .cacheSet name kind := by
  unfold addUnique
  split
  · exact hOps
  · intro x hx
    rcases Array.mem_push.mp hx with hIn | rfl
    · exact hOps x hIn
    · exact hNew

theorem addDeclaredCacheOps_cacheSet (names : Array Name) (declared : Array Fir.Wasm.Function) :
    ∀ op ∈ addDeclaredCacheOps names declared #[], ∃ name kind, op = .cacheSet name kind := by
  unfold addDeclaredCacheOps
  rw [← Array.foldl_toList]
  have step : ∀ (xs : List Name) (acc : Array RuntimeOp),
      (∀ x ∈ acc, ∃ name kind, x = .cacheSet name kind) →
      ∀ op ∈ xs.foldl (fun operations name =>
        match declared.find? (·.name == name) with
        | some fn =>
            match fn.results.toList with
            | [kind] => if kind != .erased then addUnique operations (.cacheSet name kind) else operations
            | _ => operations
        | none => operations) acc,
      ∃ name kind, op = .cacheSet name kind := by
    intro xs
    induction xs with
    | nil => intro acc hAcc; exact hAcc
    | cons nm rest ih =>
      intro acc hAcc
      rw [List.foldl_cons]
      apply ih
      cases hF : declared.find? (·.name == nm) with
      | none => simpa [hF] using hAcc
      | some fn =>
        cases hR : fn.results.toList with
        | nil => simpa [hF, hR] using hAcc
        | cons kind tl =>
          cases tl with
          | nil =>
            simp only [hR]
            split
            · exact addUnique_preserves_cacheSet hAcc ⟨nm, kind, rfl⟩
            · exact hAcc
          | cons _ _ => simpa [hF, hR] using hAcc
  exact step names.toList #[] (fun _ h => by simp at h)

private theorem routeOne_preserves_imports {m out : Fir.Wasm.Module} {name : Name}
    (routed : routeOne m name = .ok out) : out.imports = m.imports := by
  unfold routeOne at routed
  cases hSlot : m.initializers.findIdx? (· == name) <;> simp only [hSlot] at routed
  · cases routed; rfl
  · cases hFn : m.functions.findIdx? (·.name == name) <;> simp only [hFn] at routed
    · cases routed; rfl
    · rename_i idx
      cases hRes : singletonResult? m.functions[idx]!.results <;> simp only [hRes] at routed
      · cases routed
      · split at routed
        · split at routed
          · split at routed <;> cases routed <;> rfl
          · cases routed; rfl
        · cases routed

private theorem route_preserves_imports {m out : Fir.Wasm.Module} {names : Array Name}
    (routed : route m names = .ok out) : out.imports = m.imports := by
  unfold route at routed
  rw [← Array.foldlM_toList] at routed
  have go : ∀ (xs : List Name) (a b : Fir.Wasm.Module),
      xs.foldlM routeOne a = .ok b → b.imports = a.imports := by
    intro xs
    induction xs with
    | nil => intro a b h; cases h; rfl
    | cons nm rest ih =>
      intro a b h
      rw [List.foldlM_cons] at h
      cases h1 : routeOne a nm with
      | error e => simp [h1, bind, Except.bind] at h
      | ok mid =>
        simp only [h1, bind, Except.bind] at h
        exact (ih mid b h).trans (routeOne_preserves_imports h1)
  exact go names.toList m out routed

theorem ScalarProgram.cacheOnly_imports (fragment : ScalarProgram mod.program)
    (checked : Spec.checkModule .bits32 mod = true) (lowered : lower mod.program = .ok source) :
    ∀ i ∈ source.imports,
      ∃ name kind, i.key = .runtime (.cacheSet name kind) ∧
        i.signature = (RuntimeOp.cacheSet name kind).signature ∧
        (RuntimeOp.cacheSet name kind).abiWellFormed = true := by
  have internal := fragment.no_runtime checked lowered
  obtain ⟨declared, externals, _, rows, _, hWF, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp lowered
  rw [no_external fragment] at rows
  cases rows
  change collectRuntimeOps (declared ++ applyFunctions mod.program mod.program.decls declared) = #[] at internal
  have same : applyFunctions mod.program (Option.getD (Option.map (fun names : Array Name =>
      mod.program.decls.filter fun target => names.contains target.name) none) mod.program.decls) declared =
      applyFunctions mod.program mod.program.decls declared := rfl
  let ops := addDeclaredCacheOps (cachedDeclarationNames mod.program) declared #[]
  have hOpsEq : addDeclaredCacheOps (cachedDeclarationNames mod.program) declared
      (collectRuntimeOps (declared ++ applyFunctions mod.program (Option.getD (Option.map
        (fun names : Array Name => mod.program.decls.filter fun target => names.contains target.name)
        none) mod.program.decls) declared)) = ops := by
    change addDeclaredCacheOps (cachedDeclarationNames mod.program) declared
      (collectRuntimeOps (declared ++ applyFunctions mod.program mod.program.decls declared)) = ops
    rw [internal]
  intro i hi
  change i ∈ (addDeclaredCacheOps _ _ _).mapIdx runtimeImport ++ #[] at hi
  rw [Array.append_empty, hOpsEq] at hi
  obtain ⟨idx, hLt, hEq⟩ := Array.mem_iff_getElem.mp hi
  have hOpMem : ops[idx]'(by simpa [Array.size_mapIdx] using hLt) ∈ ops :=
    Array.getElem_mem _
  obtain ⟨name, kind, hOpEq⟩ := addDeclaredCacheOps_cacheSet _ _ _ hOpMem
  have hOpWF : (ops[idx]'(by simpa [Array.size_mapIdx] using hLt)).abiWellFormed = true :=
    hWF _ (by rw [hOpsEq]; exact hOpMem)
  rw [Array.getElem_mapIdx] at hEq
  subst hEq
  refine ⟨name, kind, ?_, ?_, ?_⟩
  · simp [runtimeImport, hOpEq]
  · simp [runtimeImport, hOpEq]
  · rwa [← hOpEq]

private theorem resolveImports_cacheOnly :
    ∀ (index : Nat) (imps : List Fir.Wasm.Import),
      (∀ i ∈ imps, ∃ name kind, i.key = .runtime (.cacheSet name kind) ∧
        i.signature = (RuntimeOp.cacheSet name kind).signature ∧
        (RuntimeOp.cacheSet name kind).abiWellFormed = true) →
      ∃ hosts, resolveImports .frontier index imps = .ok hosts
  | _, [], _ => ⟨[], rfl⟩
  | idx, i :: rest, hAll => by
    obtain ⟨name, kind, hKey, hSig, hWF⟩ := hAll i (List.mem_cons_self ..)
    obtain ⟨tail, hTail⟩ := resolveImports_cacheOnly (idx + 1) rest
      (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
    have hHost : hostFnIn? .frontier (.cacheSet name kind) = some (cacheSetFn name kind) := by
      cases kind <;> rfl
    have hNe : ([abiKind kind] != [abiKind kind]) = false := by
      cases kind <;> rfl
    refine ⟨{ key := i.key, function := cacheSetFn name kind } :: tail, ?_⟩
    simp [resolveImports, hKey, hSig, hWF, hHost, hNe, cacheSetFn,
      RuntimeOp.signature, hTail, Bind.bind, Except.bind, pure, Except.pure]

/-- Every compiled artifact of a `ScalarProgram` (including modules with
nullary cached constants) has only `.cacheSet` runtime imports and resolves
its concrete host table. -/
theorem ScalarProgram.compiled
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    (∀ i ∈ art.artifact.symbolic.imports, ∃ name kind, i.key = .runtime (.cacheSet name kind)) ∧
      ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts := by
  obtain ⟨lowered, compiled, routed⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨raw, lowering, imports, _, _, _⟩ :=
    Coverage.lowerWithTailCalls_preserves_module_tables compiled
  have hImpEq : art.artifact.symbolic.imports = raw.imports :=
    (route_preserves_imports routed).trans imports
  have hCache := fragment.cacheOnly_imports accepted.start.1 lowering
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨name, kind, hKey, _, _⟩ := hCache i (hImpEq ▸ hi)
    exact ⟨name, kind, hKey⟩
  · have valid := adapt_source_valid art.artifact.adaptedFromSource
    obtain ⟨hosts, hRes⟩ := resolveImports_cacheOnly 0 art.artifact.symbolic.imports.toList
      (fun i hi => hCache i (hImpEq ▸ Array.mem_toList_iff.mp hi))
    refine ⟨⟨hosts⟩, ?_⟩
    simp [FirTalos.Concrete.resolveHosts, FirTalos.Concrete.resolveHostsIn, valid, hRes,
      Bind.bind, Except.bind, pure, Except.pure]

theorem ScalarProgram.compiled_importFree
    (fragment : ScalarProgram mod.program)
    (nonempty : ∀ d ∈ mod.program.decls, d.params.isEmpty = false)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    art.artifact.symbolic.imports = #[] ∧ art.artifact.symbolic.initializers = #[] ∧
      FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok ⟨[]⟩ :=
  (fragment.importFree nonempty).compiled art accepted

end FirTalos.HostedSteps
