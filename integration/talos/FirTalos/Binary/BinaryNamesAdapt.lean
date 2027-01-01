module

public import FirTalos.Binary.BinaryNamesTyping
public import FirTalos.Correctness.Exports
import all Fir.Wasm.Validate

/-!
# The translation of a renamed module

If the original and the renamed module both translate, then the two results
differ at most in the names of the exports (`adapt_ren`). The second part is about
the table of operations and the imports of the renamed module.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Renaming

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness

variable {ρ : Name → Name}

/-- What the checker says of names, for one module. -/
theorem valid_names {m : Mod} (ok : validateModule m = .ok ()) :
    (m.imports.toList.map (·.key)).Nodup ∧ (externals m ++ defined m).Nodup ∧
      m.exports.toList.Nodup ∧ ∀ n ∈ m.exports.toList, n ∈ defined m := by
  obtain ⟨_, imports, exports, _⟩ := valid_shape ok
  obtain ⟨_, _, _, keys, _, names⟩ := (imports_iff m).mp imports
  obtain ⟨once, known⟩ := (exports_iff m).mp exports
  exact ⟨keys, names, once, known⟩

theorem externals_ren (m : Mod) : externals (renMod m ρ) = externals m := by
  unfold externals
  rw [renMod_eq]; dsimp only
  rw [Array.toList_map, List.filterMap_map]
  congr 1; funext i; exact renImport_declaration ρ i

theorem defined_ren (m : Mod) : defined (renMod m ρ) = (defined m).map ρ := by
  unfold defined
  rw [renMod_eq]; dsimp only
  rw [Array.toList_map, List.map_map, List.map_map]; rfl

/-- If the checker accepts the renamed module, the renaming merges nothing. -/
theorem apart_of_valid {m : Mod} (fixed : ∀ n ∈ externals m, ρ n = n)
    (ok : validateModule (renMod m ρ) = .ok ()) : Apart m ρ := by
  obtain ⟨keys, names, _⟩ := valid_names ok
  rw [externals_ren, defined_ren] at names
  refine ⟨fixed, names, ?_⟩
  rw [renMod_eq] at keys; dsimp only at keys
  rwa [Array.toList_map, List.map_map] at keys

/-- The pass does not rename an imported function. -/
theorem reference_external {m : Mod} (ok : validateModule m = .ok ()) :
    ∀ n ∈ externals m, BinaryNames.reference m n = n := by
  intro n ext
  have apart := (List.nodup_append.mp (valid_names ok).2.1).2.2
  exact ite_eq_right fun h => apart n ext n h rfl

theorem reference_defined {m : Mod} {n : Name} (h : n ∈ defined m) :
    BinaryNames.reference m n = binaryName n := ite_eq_left h

/-- A defined function keeps its place in the table of functions. -/
theorem position_ren {m : Mod} (A : Apart m ρ) {n : Name} (h : n ∈ defined m) :
    (renMod m ρ).functions.findIdx? (·.name == ρ n) = m.functions.findIdx? (·.name == n) := by
  obtain ⟨f, mem, name⟩ := List.mem_map.mp h
  obtain ⟨j, lt, at_⟩ := List.getElem_of_mem mem
  have lt : j < m.functions.size := by simpa using lt
  have at_ : m.functions[j] = f := by simpa using at_
  have uniq' := (List.nodup_append.mp A.names).2.1
  have uniq : (m.functions.toList.map (·.name)).Nodup := by
    exact List.Pairwise.of_map (S := (· ≠ ·)) ρ (fun a b => mt (congrArg ρ)) uniq'
  have one := findIdx_unique m.functions (·.name) uniq j lt
  have two := findIdx_unique m.functions (fun f => ρ f.name)
    (by simpa [defined, Function.comp_def] using uniq') j lt
  rw [at_, name] at one two
  rw [one, ← two, renMod_eq]
  exact TailCallRefinement.findIdx_map_eq _ _ _ _ fun f => rfl

/-- The exports of the translation, with any spelling of names. -/
def exportsAs (m : Mod) (spell : Name → String) : List Wasm.Export :=
  m.exports.toList.filterMap fun n => (m.functions.findIdx? (·.name == n)).map fun i =>
    { name := spell n, funcIdx := m.imports.size + i }

theorem exportsAs_ren {m : Mod} (A : Apart m ρ) (known : ∀ n ∈ m.exports.toList, n ∈ defined m)
    (spell : Name → String) : exportsAs (renMod m ρ) spell = exportsAs m (spell ∘ ρ) := by
  unfold exportsAs
  have e : (renMod m ρ).exports.toList = m.exports.toList.map ρ := by rw [renMod_eq]; simp
  have i : (renMod m ρ).imports.size = m.imports.size := by rw [renMod_eq]; simp
  rw [e, i, List.filterMap_map]
  generalize m.exports.toList = l at known
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, ih fun n h => known n (List.mem_cons_of_mem _ h)]
    simp only [Function.comp_apply]
    rw [position_ren A (known n List.mem_cons_self)]

theorem mapM_ren {α β γ ε : Type} {f : α → Except ε β} {g : γ → Except ε β} {r : α → γ}
    (h : ∀ a b, f a = .ok b → g (r a) = .ok b) {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    (xs.map r).mapM g = .ok ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b, one, ok⟩ := ok_bind ok
    obtain ⟨bs, more, ok⟩ := ok_bind ok
    rw [List.map_cons, List.mapM_cons, h x b one, ih more]; exact ok

/-- The translated module without its exports, in terms of the source. -/
theorem layout {m : Mod} {spell : Name → String} {a : AdaptedModule} (ok : adapt m spell = .ok a) :
    ∃ fs, m.functions.toList.mapM (FirTalos.function m) = .ok fs ∧ a.wasmModule = {
      funcs := fs
      imports := m.imports.toList.map importDecl
      memory := m.memory.map fun memory =>
        { pagesMin := memory.pagesMin, pagesMax := memory.pagesMax, data := m.dataSegments.toList.map dataSegment }
      memoryExports := m.memory.toList.filterMap fun memory => memory.exportName.map fun name => (name, 0)
      globals := globalDecls m
      exports := exportsAs m spell } := adapt_preserves_module_layout ok

theorem globals_ren {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) :
    globalDecls (renMod m ρ) = globalDecls m := by
  unfold globalDecls
  rw [cacheKinds_ren A (initializers_known ok)]; rfl

/-- The renamed module has the same translation, up to the names of exports. -/
theorem adapt_ren {m : Mod} (fixed : ∀ n ∈ externals m, ρ n = n) {spell spell' : Name → String}
    {a b : AdaptedModule} (ok : adapt m spell = .ok a) (ok' : adapt (renMod m ρ) spell' = .ok b) :
    b.wasmModule = { a.wasmModule with exports := exportsAs m (spell' ∘ ρ) } := by
  have valid := adapt_source_valid ok
  have A := apart_of_valid fixed (adapt_source_valid ok')
  obtain ⟨fs, bodies, eq⟩ := layout ok
  obtain ⟨fs', bodies', eq'⟩ := layout ok'
  have fns : (renMod m ρ).functions.toList = m.functions.toList.map (renFun ρ) := by rw [renMod_eq]; simp
  rw [fns, mapM_ren (fun f g => function_ren A valid) bodies] at bodies'
  cases bodies'
  have imports : (renMod m ρ).imports.toList.map importDecl = m.imports.toList.map importDecl := by
    rw [renMod_eq]; dsimp only
    rw [Array.toList_map, List.map_map]
    exact List.map_congr_left fun i _ => (renImport_wire ρ i).1
  rw [eq', eq, imports, globals_ren A valid, exportsAs_ren A (valid_names valid).2.2.2]
  rfl

end

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness

attribute [local instance] keyBEq keyHash

variable {ρ : Name → Name}

/-! ### The table that the checker builds is the lookup in the module -/

open Fir.Wasm (insertDeclarationCall)

theorem insert_first (t : Std.HashMap Name Signature) (k n : Name) (s : Signature) :
    (insertDeclarationCall t k s).get? n = (t.get? n).or (if k = n then some s else none) := by
  unfold insertDeclarationCall
  by_cases e : k = n
  · subst e
    cases h : t.get? k with
    | none =>
      have no : t.contains k = false := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, h]; rfl
      rw [no]; change (t.insert k s).get? k = _; rw [Std.HashMap.get?_insert]; simp
    | some v =>
      have yes : t.contains k = true := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, h]; rfl
      rw [yes]; exact h
  · rw [ite_eq_right e, Option.or_none]
    split
    · rfl
    · rw [Std.HashMap.get?_insert]; simp [e]

theorem fold_imports (l : List Import) (t : Std.HashMap Name Signature) (n : Name) :
    (l.foldl (fun calls i => match i.declaration? with
      | some k => insertDeclarationCall calls k i.signature
      | none => calls) t).get? n =
    (t.get? n).or ((l.find? (·.declaration? == some n)).map (·.signature)) := by
  induction l generalizing t with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.find?_cons]
    cases h : i.declaration? with
    | none => simp
    | some k =>
      dsimp only
      rw [insert_first]
      rw [Option.or_assoc]
      by_cases e : k = n
      · subst e; simp
      · have ne : (some k == some n) = false := by simp [e]
        rw [ne]; simp [e]

theorem fold_functions (l : List Fir.Wasm.Function) (t : Std.HashMap Name Signature) (n : Name) :
    (l.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) t).get? n =
    (t.get? n).or ((l.find? (·.name == n)).map (·.signature)) := by
  induction l generalizing t with
  | nil => simp
  | cons f l ih =>
    rw [List.foldl_cons, ih, List.find?_cons, insert_first]
    rw [Option.or_assoc]
    by_cases e : f.name = n
    · simp [e]
    · have ne : (f.name == n) = false := by simp [e]
      rw [ne]; simp [e]

theorem fold_operations (l : List Import) (t : Std.HashSet RuntimeOp) (op : RuntimeOp) :
    (l.foldl (fun calls i => match i.operation? with
      | some o => calls.insert o
      | none => calls) t).contains op = (t.contains op || l.any (·.key == .runtime op)) := by
  induction l generalizing t with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases h : i.key with
    | external k => simp only [Import.operation?, h]; rfl
    | runtime o =>
      simp only [Import.operation?, h, Std.HashSet.contains_insert]
      have e : (ImportKey.runtime o == ImportKey.runtime op) = (o == op) := rfl
      rw [e, Bool.or_comm (o == op), Bool.or_assoc]

/-- The table of the checker gives the signature that the module gives. -/
theorem checkIndex_signature (m : Mod) (t : CallTarget) : m.checkIndex.callSignature? t = m.callSignature? t := by
  cases t with
  | runtime op =>
    have h := fold_operations m.imports.toList (Std.HashSet.emptyWithCapacity m.runtimeOperations.size) op
    rw [Std.HashSet.contains_emptyWithCapacity, Bool.false_or, Array.any_toList, Array.foldl_toList] at h
    change (if m.checkIndex.runtimeCalls.contains op = true then _ else _) = if _ then _ else _
    have h : m.checkIndex.runtimeCalls.contains op = _ := h
    rw [h]
  | declaration n =>
    simp only [CheckIndex.callSignature?, Module.callSignature?, Module.checkIndex]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have a := fold_functions m.functions.toList (m.imports.toList.foldl (fun calls i => match i.declaration? with
      | some k => insertDeclarationCall calls k i.signature
      | none => calls) (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size))) n
    rw [fold_imports, Std.HashMap.get?_emptyWithCapacity, Option.none_or, Array.find?_toList, Array.find?_toList] at a
    refine a.trans ?_
    cases m.imports.find? (·.declaration? == some n) <;> rfl

/-! ### Operations -/

/-- The operations that some code calls. -/
def operations (c : Code) : List RuntimeOp :=
  (callees c).filterMap fun | .runtime op => some op | .declaration _ => none

theorem callees_cons (i : Instr) (c : Code) : callees (i :: c) = callees [i] ++ callees c := by
  cases i <;> simp [callees]

theorem operations_cons (i : Instr) (c : Code) : operations (i :: c) = operations [i] ++ operations c := by
  unfold operations; rw [callees_cons, List.filterMap_append]

theorem callees_ren (c : Code) : callees (renCode ρ c) = (callees c).map (renTarget ρ) := by
  cases c with
  | nil => rw [renCode_nil, callees]; rfl
  | cons i c =>
    rw [renCode_cons]
    have ih := callees_ren c
    by_cases h : flat i = true
    · have h' : flat (renInstr ρ i) = true := by cases i <;> first | rfl | cases h
      rw [callees_flat h', callees_flat h, ih]
    cases i with
    | call t => rw [renInstr, callees, callees, ih]; rfl
    | block l b | loop l b => rw [renInstr, callees, callees, ih, callees_ren b, List.map_append]
    | ifElse a b => rw [renInstr, callees, callees, ih, callees_ren a, callees_ren b, List.map_append, List.map_append]
    | _ => exact absurd rfl h
termination_by sizeOf c

theorem operations_ren (c : Code) : operations (renCode ρ c) = (operations c).map (renOp ρ) := by
  unfold operations
  rw [callees_ren, List.filterMap_map, List.map_filterMap]
  congr 1; funext t; cases t <;> rfl

abbrev visit := collectRuntimeOpsFrom.collectInstruction

/-- The set holds what the array holds. -/
def Sync (s : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop := ∀ op, s.2.contains op = s.1.contains op

theorem visit_eq (c : Code) (s : Array RuntimeOp × Std.HashSet RuntimeOp) (h : Sync s) :
    Sync (c.foldl visit s) ∧ (c.foldl visit s).1 = (operations c).foldl addUnique s.1 := by
  cases c with
  | nil => exact ⟨h, by simp [operations, callees]⟩
  | cons i c =>
    have one : Sync (visit s i) ∧ (visit s i).1 = (operations [i]).foldl addUnique s.1 := by
      rw [visit, collectRuntimeOpsFrom.collectInstruction.eq_def]
      by_cases f : flat i = true
      · have e : operations [i] = [] := by unfold operations; rw [callees_flat f, callees]; rfl
        rw [e]
        cases i <;> first | exact ⟨h, rfl⟩ | cases f
      cases i with
      | call t =>
        cases t with
        | declaration n => exact ⟨h, by simp [operations, callees]⟩
        | runtime op =>
          have e : operations [.call (.runtime op)] = [op] := by simp [operations, callees]
          rw [e]
          simp only [List.foldl_cons, List.foldl_nil, addUnique, ← h op]
          split
          · exact ⟨h, rfl⟩
          · refine ⟨fun o => ?_, rfl⟩
            simp only [Std.HashSet.contains_insert, h o, Array.contains_push]
            rw [Bool.or_comm, BEq.comm]
      | block l b | loop l b =>
        have e : ∀ x : Instr, x = .block l b ∨ x = .loop l b → operations [x] = operations b := by
          rintro x (rfl | rfl) <;> simp [operations, callees]
        rw [e _ (by simp)]; exact visit_eq b s h
      | ifElse a b =>
        have e : operations [.ifElse a b] = operations a ++ operations b := by simp [operations, callees]
        rw [e, List.foldl_append]
        obtain ⟨h', eq⟩ := visit_eq a s h
        rw [← eq]; exact visit_eq b _ h'
      | _ => exact absurd rfl f
    rw [List.foldl_cons, operations_cons, List.foldl_append, ← one.2]
    exact visit_eq c _ one.1
termination_by sizeOf c

/-- The table of operations, as one list pass. -/
theorem collect_eq (fs : Array Fir.Wasm.Function) :
    collectRuntimeOps fs = (fs.toList.flatMap fun f => operations f.body).foldl addUnique #[] := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList (xs := fs)]
  have first : ∀ s, Sync s → (fs.toList.foldl (fun state f => f.body.foldl visit state) s).1 =
      (fs.toList.flatMap fun f => operations f.body).foldl addUnique s.1 := by
    induction fs.toList with
    | nil => intro s _; rfl
    | cons f l ih =>
      intro s h
      obtain ⟨h', eq⟩ := visit_eq f.body s h
      rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ← eq]; exact ih _ h'
  exact first (#[], _) fun op => by simp

theorem addUnique_mem {l : List RuntimeOp} {acc : Array RuntimeOp} {x : RuntimeOp} (h : x ∈ l ∨ x ∈ acc) :
    x ∈ l.foldl addUnique acc := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldl_cons]
    refine ih ?_
    have keep : x ∈ acc → x ∈ addUnique acc a := by
      intro h; unfold addUnique; split
      · exact h
      · exact Array.mem_push.mpr (.inl h)
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · refine .inr ?_
        unfold addUnique; split
        · next h => simpa using h
        · exact Array.mem_push.mpr (.inr rfl)
      · exact .inl h
    · exact .inr (keep h)

private theorem nodup_addUnique_fold {l : List RuntimeOp} {acc : Array RuntimeOp}
    (hAcc : acc.toList.Nodup) : (l.foldl addUnique acc).toList.Nodup := by
  induction l generalizing acc with
  | nil => exact hAcc
  | cons a rest ih =>
    rw [List.foldl_cons]
    apply ih
    unfold addUnique
    split
    · exact hAcc
    · rename_i hNot
      rw [Array.toList_push, List.nodup_append]
      refine ⟨hAcc, List.nodup_singleton a, ?_⟩
      intro x hx y hy eq
      rw [List.mem_singleton.mp hy] at eq
      subst eq
      exact hNot (by simpa using hx)

private theorem collectRuntimeOps_nodup (fs : Array Fir.Wasm.Function) :
    (collectRuntimeOps fs).toList.Nodup := by
  rw [collect_eq]
  exact nodup_addUnique_fold List.nodup_nil

theorem inj_of_nodup {α β : Type} {r : α → β} {l : List α} (h : (l.map r).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (eq : r a = r b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := (List.nodup_iff_eq_of_getElem_eq.mp h) i j (by simpa using hi) (by simpa using hj) (by simpa using eq)
  subst this; rfl

theorem nodup_map {α β : Type} {r : α → β} {l : List α} (h : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, r a = r b → a = b) : (l.map r).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne (inj _ ha _ hb eq)) h

theorem addUnique_map (r : RuntimeOp → RuntimeOp) (l : List RuntimeOp) (acc : Array RuntimeOp)
    (inj : ∀ a ∈ l.foldl addUnique acc, ∀ b ∈ l.foldl addUnique acc, r a = r b → a = b) :
    (l.map r).foldl addUnique (acc.map r) = (l.foldl addUnique acc).map r := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons] at inj
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih _ inj]
    congr 1
    have same : (acc.map r).contains (r a) = acc.contains a := by
      rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem, Array.mem_map]
      constructor
      · rintro ⟨b, mem, eq⟩
        have hb : b ∈ l.foldl addUnique (addUnique acc a) := by
          have : b ∈ (a :: l).foldl addUnique acc := addUnique_mem (.inr mem)
          exact this
        have ha : a ∈ l.foldl addUnique (addUnique acc a) := by
          have : a ∈ (a :: l).foldl addUnique acc := addUnique_mem (.inl List.mem_cons_self)
          exact this
        rw [← inj b hb a ha eq]; exact mem
      · exact fun h => ⟨a, h, rfl⟩
    unfold addUnique
    rw [same]; split <;> simp

/-- The table of operations of the renamed functions. -/
theorem collect_ren (fs : Array Fir.Wasm.Function)
    (inj : ((collectRuntimeOps fs).toList.map (renOp ρ)).Nodup) :
    collectRuntimeOps (fs.map (renFun ρ)) = (collectRuntimeOps fs).map (renOp ρ) := by
  have inj' : ∀ a ∈ collectRuntimeOps fs, ∀ b ∈ collectRuntimeOps fs, renOp ρ a = renOp ρ b → a = b := by
    intro a ha b hb eq
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hb
    have := (List.nodup_iff_eq_of_getElem_eq.mp inj) i j (by simpa using hi) (by simpa using hj)
      (by simpa using eq)
    subst this; rfl
  rw [collect_eq] at inj' ⊢
  have step := addUnique_map (renOp ρ) _ #[] inj'
  rw [Array.map_empty] at step
  rw [collect_eq, ← step]
  congr 1
  rw [Array.toList_map, List.flatMap_map, List.map_flatMap]
  congr 1; funext f; exact operations_ren f.body

/-! ### The parts of the checker, after the renaming -/

theorem renOp_wellFormed (op : RuntimeOp) : (renOp ρ op).abiWellFormed = op.abiWellFormed := by cases op <;> rfl
theorem renOp_closure (op : RuntimeOp) : (renOp ρ op).isClosure = op.isClosure := by cases op <;> rfl
theorem renOp_stem (op : RuntimeOp) : (renOp ρ op).stem = op.stem := by cases op <;> rfl
theorem renOp_target (op : RuntimeOp) : (renOp ρ op).closureTarget? = op.closureTarget?.map ρ := by cases op <;> rfl
theorem renOp_descriptor (op : RuntimeOp) : (renOp ρ op).closureDescriptor? = op.closureDescriptor? := by
  cases op <;> rfl

theorem operations_valid_ren (l : List RuntimeOp) (i : Nat) :
    validateOperations (l.map (renOp ρ)) i = validateOperations l i := by
  induction l generalizing i with
  | nil => rfl
  | cons op l ih => simp only [List.map_cons, validateOperations, renOp_wellFormed, renOp_closure, ih]

theorem runtimeImport_ren (i : Nat) (op : RuntimeOp) :
    runtimeImport i (renOp ρ op) = renImport ρ (runtimeImport i op) := by
  simp only [runtimeImport, renImport, renOp_stem, renOp_signature]

theorem import_beq_ren {i j : Import} (h : (i == j) = true) : (renImport ρ i == renImport ρ j) = true := by
  obtain ⟨k, a, b, c, d⟩ := i
  obtain ⟨k', a', b', c', d'⟩ := j
  have h : (k == k' && (a == a' && (b == b' && (c == c' && d == d')))) = true := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨key, rest⟩ := h
  have key := eq_of_beq key
  subst key
  cases k with
  | runtime op =>
    change (ImportKey.runtime (renOp ρ op) == ImportKey.runtime (renOp ρ op) &&
      (a == a' && (b == b' && (c == c' && d == d')))) = true
    simp only [Bool.and_eq_true]; exact ⟨beq_self_eq_true _, rest⟩
  | external n =>
    change (ImportKey.external n == ImportKey.external n &&
      (a == a' && (b == b' && (c == c' && d == d')))) = true
    simp only [Bool.and_eq_true]; exact ⟨beq_self_eq_true _, rest⟩

theorem externals_valid_ren (l : List Import) (i : Nat) (ok : validateImportPrefix.go l i = .ok ()) :
    validateImportPrefix.go (l.map (renImport ρ)) i = .ok () := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons]
    rw [validateImportPrefix.go] at ok ⊢
    cases k : a.key with
    | runtime op => rw [k] at ok; cases ok
    | external n =>
      have same : renImport ρ a = a := by unfold renImport; rw [k]
      rw [k] at ok
      rw [same, k]
      dsimp only at ok ⊢
      cases t : a.externalTypes? with
      | none => rw [t] at ok; cases ok
      | some types =>
        rw [t] at ok
        dsimp only at ok ⊢
        cases s : types.signature with
        | error => rw [s] at ok; cases ok
        | ok s' =>
          rw [s] at ok
          dsimp only at ok ⊢
          split at ok
          · next h => rw [ite_eq_left h]; exact ih _ ok
          · cases ok

theorem prefix_ren (e l : List Import) (i : Nat) (ok : validateImportPrefix e l i = .ok ()) :
    validateImportPrefix (e.map (renImport ρ)) (l.map (renImport ρ)) i = .ok () := by
  induction e generalizing l i with
  | nil => rw [validateImportPrefix.eq_def] at ok; rw [List.map_nil, validateImportPrefix.eq_def]; exact externals_valid_ren l i ok
  | cons a e ih =>
    cases l with
    | nil => rw [validateImportPrefix] at ok; cases ok
    | cons b l =>
      rw [validateImportPrefix] at ok
      split at ok
      · next h =>
        rw [List.map_cons, List.map_cons, validateImportPrefix, ite_eq_left (import_beq_ren h)]
        exact ih l _ ok
      · cases ok

/-- The runtime operations come first among the imports. -/
theorem prefix_keys (e l : List Import) (i : Nat) (ok : validateImportPrefix e l i = .ok ()) :
    e.map (·.key) <+: l.map (·.key) := by
  induction e generalizing l i with
  | nil => exact List.nil_prefix
  | cons a e ih =>
    cases l with
    | nil => rw [validateImportPrefix] at ok; cases ok
    | cons b l =>
      rw [validateImportPrefix] at ok
      split at ok
      · next h =>
        have h : (b.key == a.key && (b.moduleName == a.moduleName && (b.itemName == a.itemName &&
          (b.signature == a.signature && b.externalTypes? == a.externalTypes?)))) = true := h
        simp only [Bool.and_eq_true] at h
        rw [List.map_cons, List.map_cons, eq_of_beq h.1, List.prefix_cons_inj]
        exact ih l _ ok
      · cases ok

theorem renImport_key (i : Import) : (renImport ρ i).key =
    match i.key with | .runtime op => .runtime (renOp ρ op) | .external n => .external n := by
  unfold renImport; split <;> simp_all

/-- The renaming does not merge two operations of the table. -/
theorem table_apart {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) :
    (m.runtimeOperations.toList.map (renOp ρ)).Nodup := by
  obtain ⟨_, imports, _⟩ := valid_shape ok
  obtain ⟨_, _, first, _⟩ := (imports_iff m).mp imports
  have keys := A.keys
  have eq : (m.imports.toList.map fun i => (renImport ρ i).key) =
      (m.imports.toList.map (·.key)).map fun k => match k with
        | .runtime op => .runtime (renOp ρ op) | .external n => .external n := by
    rw [List.map_map]; exact List.map_congr_left fun i _ => renImport_key i
  rw [eq] at keys
  have sub := ((prefix_keys _ _ _ first).map fun k => match k with
        | .runtime op => ImportKey.runtime (renOp ρ op) | .external n => .external n).sublist
  have once := keys.sublist sub
  have ops : ((m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key)) =
      m.runtimeOperations.toList.map ImportKey.runtime := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [runtimeImport]
  rw [ops, List.map_map] at once
  have once : ((m.runtimeOperations.toList.map (renOp ρ)).map ImportKey.runtime).Nodup := by
    rw [List.map_map]; exact once
  exact List.Pairwise.of_map (S := (· ≠ ·)) ImportKey.runtime (fun a b => mt (congrArg _)) once

/-- The collector deduplicates a function array in its own order. When
all collected operations are in the validated table, renaming preserves
their distinctness, including for the checked-decrement pass. -/
theorem collected_apart {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ())
    {fs : Array Fir.Wasm.Function}
    (covered : ∀ op ∈ collectRuntimeOps fs, op ∈ m.runtimeOperations) :
    ((collectRuntimeOps fs).toList.map (renOp ρ)).Nodup := by
  have table := table_apart A ok
  refine nodup_map (collectRuntimeOps_nodup fs) fun a ha b hb eq => ?_
  exact inj_of_nodup table
    (Array.mem_toList_iff.mpr (covered a (Array.mem_toList_iff.mp ha)))
    (Array.mem_toList_iff.mpr (covered b (Array.mem_toList_iff.mp hb))) eq

theorem imports_ren {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) :
    shapeImports (renMod m ρ) = .ok () := by
  obtain ⟨_, imports, _⟩ := valid_shape ok
  obtain ⟨ops, valid, first, _, wire, _⟩ := (imports_iff m).mp imports
  rw [imports_iff]
  have fns : (renMod m ρ).functions = m.functions.map (renFun ρ) := rfl
  have os : (renMod m ρ).runtimeOperations = m.runtimeOperations.map (renOp ρ) := rfl
  have is : (renMod m ρ).imports = m.imports.map (renImport ρ) := rfl
  have collectRen := collect_ren m.functions (collected_apart A ok fun op => ops.1 op)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro op hop
    rw [os, Array.mem_map]
    rw [fns, collectRen, Array.mem_map] at hop
    obtain ⟨op0, hop0, rfl⟩ := hop
    exact ⟨op0, ops.1 op0 hop0, rfl⟩
  · intro op hop
    rw [os, Array.mem_map] at hop
    obtain ⟨op0, hop0, rfl⟩ := hop
    rcases ops.2 op0 hop0 with hCol | hDC
    · left
      rw [fns, collectRen, Array.mem_map]
      exact ⟨op0, hCol, rfl⟩
    · right
      cases op0 with
      | cacheSet n k =>
          have hRenC : renOp ρ (.cacheSet n k) = .cacheSet (ρ n) k := rfl
          rw [hRenC]
          simp only [isDeclaredInitializerCacheSet, Bool.and_eq_true] at hDC ⊢
          have hInitMem : n ∈ m.initializers := Array.contains_iff_mem.mp hDC.1
          refine ⟨Array.contains_iff_mem.mpr (Array.mem_map.mpr ⟨n, hInitMem, rfl⟩), ?_⟩
          cases hSig : m.checkIndex.callSignature? (.declaration n) with
          | none => simp [hSig] at hDC
          | some sig =>
              rw [hSig] at hDC
              have hPubSig : m.callSignature? (.declaration n) = some sig := by
                rw [← checkIndex_signature]; exact hSig
              obtain ⟨idx, hIdx⟩ := resolved_of_signature hPubSig
              have hSig' : (renMod m ρ).checkIndex.callSignature? (.declaration (ρ n)) = some sig := by
                change (renMod m ρ).checkIndex.callSignature? (renTarget ρ (.declaration n)) = some sig
                rw [checkIndex_signature, signature_ren A hIdx]
                exact hPubSig
              rw [hSig']
              exact hDC.2
      | _ => simp [isDeclaredInitializerCacheSet] at hDC
  · rw [os, Array.toList_map, operations_valid_ren]; exact valid
  · have e : ((m.runtimeOperations.map (renOp ρ)).mapIdx runtimeImport).toList =
        (m.runtimeOperations.mapIdx runtimeImport).toList.map (renImport ρ) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj; simp [runtimeImport_ren]
    rw [os, is, e, Array.toList_map]; exact prefix_ren _ _ _ first
  · rw [is, Array.toList_map, List.map_map]; exact A.keys
  · rw [is, Array.map_map, ← wire]
    congr 2; funext i
    have w := renImport_wire ρ i
    simp only [Function.comp_apply, w.2.2.2.1, w.2.2.2.2]
  · rw [externals_ren, defined_ren]; exact A.names

end

end FirTalos.Renaming
