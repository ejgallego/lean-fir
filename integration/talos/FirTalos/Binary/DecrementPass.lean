module

public import FirTalos.Binary.DecrementCode
import all FirTalos.TailCallRefinementStatic
import all Fir.Wasm.Emit.ResidentRelease

/-!
# Leaving out decrements: the theorem

The hosts of a module are found by the key of an import, so a call finds the same
host function before and after the pass (`callee`), although the imports are
collected again. `rawAt_pass` says that hosted runs of the module after the pass
are the hosted runs before it.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit.ResidentRelease FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementInstructions)
open private list_mapM_length list_mapM_getElem? from FirTalos.TailCallRefinementStatic

variable {g : Function → Function} {m : Module} {spell : Lean.Name → String} {pre post : AdaptedModule}

theorem pass_functions : (pass g m).functions = m.functions.map (specializeCheckedDecrementFunction ∘ g) := by
  simp only [pass, specializeCheckedDecrements, Array.map_map]

theorem pass_imports : ∃ ops : Array RuntimeOp,
    (pass g m).imports = ops.mapIdx runtimeImport ++ m.imports.filter (·.operation?.isNone) := ⟨_, rfl⟩

/-! ## Imports and calls -/

theorem first_index {α : Type} {xs : List α} {p : α → Bool} {k : Nat} (h : xs.findIdx? p = some k) :
    ∃ x, xs[k]? = some x ∧ p x = true ∧ xs.find? p = some x := by
  obtain ⟨lt, yes, first⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨xs[k], List.getElem?_eq_getElem lt, yes, List.find?_eq_some_iff_getElem.mpr ⟨yes, k, lt, rfl, ?_⟩⟩
  intro j hj
  simpa using first j hj

theorem array_index {α : Type} (xs : Array α) (p : α → Bool) : xs.findIdx? p = xs.toList.findIdx? p := by
  cases xs
  simp

/-- Imports of declarations stay, in the same order. -/
theorem external_same {name : Lean.Name} :
    (pass g m).imports.toList.find? (fun i => i.declaration? == some name) =
      m.imports.toList.find? fun i => i.declaration? == some name := by
  obtain ⟨ops, imports⟩ := pass_imports (g := g) (m := m)
  rw [imports, Array.toList_append, List.find?_append, Array.toList_filter, List.find?_filter]
  have none_ : (ops.mapIdx runtimeImport).toList.find? (fun i => i.declaration? == some name) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨i, _, rfl⟩ := by simpa using hx
    simp [runtimeImport, Import.declaration?]
  rw [none_, Option.none_or]
  congr 1
  funext i
  cases key : i.key <;> simp [Import.declaration?, Import.operation?, key]
  exact (beq_eq_decide _ _).symm

theorem import_at {m : Module} {spell : Lean.Name → String} {pre : AdaptedModule} (h : FirTalos.adapt m spell = .ok pre) (k : Nat) :
    pre.wasmModule.imports[k]? = m.imports[k]?.map importDecl := by
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout h
  rw [layout]
  simp

theorem imports_length {m : Module} {spell : Lean.Name → String} {pre : AdaptedModule} (h : FirTalos.adapt m spell = .ok pre) :
    pre.wasmModule.imports.length = m.imports.size := by
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout h
  rw [layout]
  simp

theorem host_at {hosts : FirTalos.Concrete.ResolvedHosts} {k : Nat} {h : FirTalos.Concrete.ResolvedHost} (found : hosts.hosts[k]? = some h) :
    hosts.env.funcs[k]? = some h.function := by
  simp [FirTalos.Concrete.ResolvedHosts.env, found]

/-- A call of a runtime operation goes to an import with the signature of the
operation, and to its host function. -/
theorem runtime_host {m : Module} {spell : Lean.Name → String} {pre : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt m spell = .ok pre) (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) {op : RuntimeOp} {k : Nat}
    (index : callIndex? m (.runtime op) = some k) :
    ∃ imp h, pre.wasmModule.imports[k]? = some imp ∧ hosts.env.funcs[k]? = some h ∧ FirTalos.Concrete.hostFn? op = some h ∧
      imp.params.length = op.signature.params.size ∧ imp.results.length = op.signature.results.size := by
  simp only [callIndex?, findImportTarget?, array_index] at index
  obtain ⟨i, at_, key, _⟩ := first_index index
  have key : i.key = .runtime op := by
    cases e : i.key <;> simp [Import.operation?, e] at key
    rw [key]
  rw [Array.getElem?_toList] at at_
  obtain ⟨h, found, fn, sig⟩ := FirTalos.Concrete.resolveHosts_runtime_at resolved at_ key
  exact ⟨importDecl i, h.function, by rw [import_at adapted, at_]; rfl, host_at found, fn,
    by simp [importDecl, sig], by simp [importDecl, sig]⟩

/-- An import of a declaration fixes its host function. -/
theorem external_host {m m' : Module} {hosts hosts' : FirTalos.Concrete.ResolvedHosts} (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    (resolved' : FirTalos.Concrete.resolveHosts m' = .ok hosts') {i : Import} {name : Lean.Name} {k k' : Nat}
    (key : i.key = .external name) (at_ : m.imports[k]? = some i) (at' : m'.imports[k']? = some i) :
    hosts'.env.funcs[k']? = hosts.env.funcs[k]? := by
  obtain ⟨types, kind, h, a1, a2, _, a3, a4⟩ := FirTalos.Concrete.resolveHosts_external_at resolved at_ key
  obtain ⟨types', kind', h', b1, b2, _, b3, b4⟩ := FirTalos.Concrete.resolveHosts_external_at resolved' at' key
  rw [host_at a3, host_at b3, a4, b4]
  rw [a1] at b1
  cases b1
  rw [a2] at b2
  cases kind <;> cases kind' <;> simp at b2
  · rfl
  · subst b2; rfl

theorem names_same (names : ∀ f, (g f).name = f.name) (name : Lean.Name) :
    (pass g m).functions.findIdx? (·.name == name) = m.functions.findIdx? (·.name == name) := by
  rw [pass_functions]
  exact TailCallRefinement.findIdx_map_eq m.functions _ _ _ fun f => by
    simp [specializeCheckedDecrementFunction, names]

/-- The two indices of one target name the same function. -/
theorem callee {hosts hosts' : FirTalos.Concrete.ResolvedHosts} (names : ∀ f, (g f).name = f.name)
    (adapted : FirTalos.adapt m spell = .ok pre) (adapted' : FirTalos.adapt (pass g m) spell = .ok post)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) (resolved' : FirTalos.Concrete.resolveHosts (pass g m) = .ok hosts')
    {target : CallTarget} {k k' : Nat} (index : callIndex? m target = some k)
    (index' : callIndex? (pass g m) target = some k') :
    Callee pre.wasmModule post.wasmModule hosts.env hosts'.env k k' := by
  cases target with
  | runtime op =>
    obtain ⟨imp, h, a1, a2, a3, a4, a5⟩ := runtime_host adapted resolved index
    obtain ⟨imp', h', b1, b2, b3, b4, b5⟩ := runtime_host adapted' resolved' index'
    rw [a3] at b3
    cases b3
    exact .host a1 b1 (by rw [a4, b4]) (by rw [a5, b5]) (by rw [a2, b2])
  | declaration name =>
    have same := external_same (g := g) (m := m) (name := name)
    simp only [callIndex?, findImportTarget?, findFunctionTarget?, array_index (Module.imports _)] at index index'
    cases e : m.imports.toList.findIdx? fun i => i.declaration? == some name with
    | some j =>
      cases e' : (pass g m).imports.toList.findIdx? fun i => i.declaration? == some name with
      | none =>
        obtain ⟨i, _, yes, found⟩ := first_index e
        rw [found] at same
        rw [List.findIdx?_eq_none_iff] at e'
        have := List.mem_of_find?_eq_some same
        exact absurd yes (by simpa using e' i this)
      | some j' =>
        obtain ⟨i, at_, yes, found⟩ := first_index e
        obtain ⟨i', at', _, found'⟩ := first_index e'
        rw [found, found'] at same
        cases same
        rw [e] at index
        rw [e'] at index'
        cases index
        cases index'
        have key : i.key = .external name := by
          cases e : i.key <;> simp [Import.declaration?, e] at yes
          rw [yes]
        rw [Array.getElem?_toList] at at_ at'
        exact .host (by rw [import_at adapted, at_]; rfl) (by rw [import_at adapted', at']; rfl) rfl rfl
          (external_host resolved resolved' key at_ at')
    | none =>
      cases e' : (pass g m).imports.toList.findIdx? fun i => i.declaration? == some name with
      | some j' =>
        obtain ⟨i, _, yes, found⟩ := first_index e'
        rw [found] at same
        rw [List.findIdx?_eq_none_iff] at e
        have := List.mem_of_find?_eq_some same.symm
        exact absurd yes (by simpa using e i this)
      | none =>
        rw [e] at index
        rw [e', names_same names] at index'
        cases found : m.functions.findIdx? (·.name == name) with
        | none => rw [found] at index; cases index
        | some j =>
          rw [found] at index index'
          cases index
          cases index'
          refine .func ?_ ?_ ?_
          · rw [import_at adapted, Array.getElem?_eq_none (by dsimp only; omega)]; rfl
          · rw [import_at adapted', Array.getElem?_eq_none (by dsimp only; omega)]; rfl
          · rw [imports_length adapted, imports_length adapted']; dsimp only; omega

/-! ## The modules are linked -/

theorem valid_of_adapt {m : Module} {spell : Lean.Name → String} {pre : AdaptedModule}
    (h : FirTalos.adapt m spell = .ok pre) : validateModule m = .ok () := by
  unfold FirTalos.adapt at h
  cases e : validateModule m with
  | ok => rfl
  | error => simp [e, Bind.bind, Except.bind] at h

theorem functions_at {m : Module} {spell : Lean.Name → String} {pre : AdaptedModule}
    (h : FirTalos.adapt m spell = .ok pre) :
    pre.wasmModule.funcs.length = m.functions.size ∧ ∀ {j : Nat} {f : Function}, m.functions[j]? = some f →
      ∃ w, pre.wasmModule.funcs[j]? = some w ∧ FirTalos.function m f = .ok w ∧ validateFunction m f = .ok () := by
  obtain ⟨fs, mapped, layout⟩ := adapt_preserves_module_layout h
  rw [layout]
  refine ⟨by simpa using list_mapM_length mapped, fun {j f} at_ => ?_⟩
  have at_ : m.functions.toList[j]? = some f := by simpa using at_
  obtain ⟨w, found, ok⟩ := list_mapM_getElem? mapped at_
  exact ⟨w, found, ok, validateFunction_ok_of_validateModule m f (valid_of_adapt h) (List.mem_of_getElem? at_)⟩

theorem Refined.names {f f₁ : Function} (h : Refined f f₁) (v : Lean.FVarId) :
    findFVar? (slots f) v = findFVar? (slots f₁) v := by
  refine index_of_names ?_ v
  have := congrArg (List.map Prod.fst) h.locals
  simp only [List.map_map] at this
  simp only [slots, List.map_append, h.params]
  exact congrArg _ this.symm

/-- The function at this place of the module, with its refined kinds. -/
def source (g : Function → Function) (m : Module) (j : Nat) : Option Function := m.functions[j]?.map g

theorem hosted_same {σ : Type} {m n : Wasm.Module} {env env' : Wasm.HostEnv σ} {i : Wasm.Instruction}
    (h : HostedTrace.hostedAtomic i = true) (st : Wasm.Store σ) (ls : Wasm.Locals) :
    Wasm.execOne 1 n st ls i env' = Wasm.execOne 1 m st ls i env := by
  cases i <;> first
    | (cases h; done)
    | (rw [Wasm.execOne.eq_def, Wasm.execOne.eq_def])

theorem adapted_linked {hosts hosts' : FirTalos.Concrete.ResolvedHosts} (refined : ∀ f, Refined f (g f))
    (adapted : FirTalos.adapt m spell = .ok pre) (adapted' : FirTalos.adapt (pass g m) spell = .ok post)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    (resolved' : FirTalos.Concrete.resolveHosts (pass g m) = .ok hosts') :
    Linked (rules m (pass g m)) (source g m) HostedTrace.hostedAtomic pre.wasmModule post.wasmModule
      hosts.env hosts'.env where
  same yes _ st ls := hosted_same yes st ls
  get _ := rfl
  callee := fun ⟨_, index, index'⟩ => callee (fun f => (refined f).name) adapted adapted' resolved resolved' index index'
  body := by
    intro j f₁ found
    obtain ⟨f, at_, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨w, a1, a2, a3⟩ := (functions_at adapted).2 at_
    have at' : (pass g m).functions[j]? = some (specializeCheckedDecrementFunction (g f)) := by
      rw [pass_functions, Array.getElem?_map, at_]; rfl
    obtain ⟨w', b1, b2, b3⟩ := (functions_at adapted').2 at'
    refine ⟨w, w', a1, b1, ?_, ?_, ?_, ?_⟩
    · rw [(function_preserves_signature a2).1, (function_preserves_signature b2).1]
      simp only [specializeCheckedDecrementFunction, (refined f).params]
    · rw [(function_preserves_signature a2).2.1, (function_preserves_signature b2).2.1]
      have := congrArg (List.map (valueType ∘ Prod.snd)) (refined f).locals
      simp only [List.map_map] at this
      exact this
    · rw [(function_preserves_signature a2).2.2, (function_preserves_signature b2).2.2]
      simp only [specializeCheckedDecrementFunction, (refined f).results]
    · obtain ⟨body, a4, a5⟩ := function_preserves_body a2
      obtain ⟨body', b4, b5⟩ := function_preserves_body b2
      rw [a5, b5]
      refine body_code (refined f).names (refined f).names ?_ a3 b3 a4 b4
      rw [← (refined f).body]
      exact spec_function _
  missing := by
    intro j none_
    have none_ : m.functions[j]? = none := by simpa [source] using none_
    have size := Array.getElem?_eq_none_iff.mp none_
    refine ⟨List.getElem?_eq_none (by rw [(functions_at adapted).1]; exact size),
      List.getElem?_eq_none (by rw [(functions_at adapted').1, pass_functions, Array.size_map]; exact size)⟩
  drops := by
    rintro f i k ⟨_, a, o, index⟩
    obtain ⟨imp, _, a1, _, _, a2, a3⟩ := runtime_host adapted resolved index
    exact ⟨imp, a1, a2, a3⟩

end FirTalos.DecrementPass
