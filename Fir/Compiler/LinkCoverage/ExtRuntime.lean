import Fir.Compiler.LinkCoverage.ExtProviders

/-!
# The in-place `getObjTagNat` provider

The first batch may already have installed `getTag` and `isShared` when it
replaces this import. The functions before the replacement contain no
runtime calls. All later runtime rewrites therefore leave that part of
the helper list alone.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal Provider

namespace TagCoverage
open ResidentRuntime

section
open Lean Elab Command in
local elab "open_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.getObjTagNatFunction as tagFn
end

abbrev name := getObjTagNatDeclaration

theorem signature : tagFn.signature = getObjTagNatSignature :=
  sig_eq_of_beq _ _ (by decide +kernel)

theorem checked (m : Fir.Wasm.Module) (mem : m.memory = some residentMemory) :
    validateFunctionWithIndex m.checkIndex m tagFn = .ok () :=
  validateFunction_of_checkFnOk coreMemRefModule m tagFn
    (by decide +kernel) (by decide +kernel) (fun _ => by simp [mem])
    (fun i k h => False.elim (coreMemRefModule_no_globs i k h))
    (fun t s h => False.elim (coreMemRefModule_no_calls t s h)) (by decide +kernel)

theorem zero : coreFamilyOfName name = 0 := by decide +kernel

theorem safe : name ≠ rlRewriteProbeName := by decide +kernel

theorem inert : tagFn.body.all noRuntimeOpBool = true ∧
    tagFn.body.all noGlobalAccessBool = true := by decide +kernel

def Inert (fs : Array Function) : Prop :=
  ∀ f ∈ fs.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i

theorem tag_inert : Inert #[tagFn] := by
  intro f hf i hi
  rw [List.mem_singleton.mp hf] at hi
  exact noRuntimeOp_of_bool i (List.all_eq_true.mp inert.1 _ hi)

theorem Inert.fold {fs : Array Function} (h : Inert fs)
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) :
    fs.toList.foldl (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) st = st := by
  change (∀ f ∈ fs.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i) at h
  generalize fs.toList = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons f l ih =>
    rw [List.foldl_cons, collectRuntimeOps_noRuntimeOp_foldl _ _ (h f List.mem_cons_self)]
    exact ih fun g hg => h _ (List.mem_cons_of_mem _ hg)

theorem Inert.map {fs : Array Function} (h : Inert fs)
    (fn : List Instruction → List Instruction)
    (id : ∀ b, (∀ i ∈ b, NoRuntimeOpInstr i) → fn b = b) :
    (fs.map fun f => { f with body := fn f.body }) = fs := by
  apply Array.ext (by simp)
  intro i hi hj
  rw [Array.getElem_map]
  rw [id _ (h fs[i] (Array.getElem_mem_toList hj))]

/-- At the probe, the common earlier helpers may be followed by one
extra function on the real side. It cannot be a core runtime helper. -/
structure Frame where
  earlier : Array Function
  extra : Array Function
  earlierNR : Inert earlier
  extraNR : Inert extra
  extraZero : ∀ f ∈ extra.toList, coreFamilyOfName f.name = 0

def Frame.empty : Frame :=
  ⟨#[], #[], (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

def Frame.insert (fs : Array Function) (nr : Inert fs) : Frame :=
  ⟨fs, #[tagFn], nr, tag_inert, by
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact zero⟩

def Frame.actual (fr : Frame) : Array Function := fr.earlier ++ fr.extra

theorem Frame.inert (fr : Frame) : Inert fr.actual := by
  intro f hf
  rw [actual, Array.toList_append, List.mem_append] at hf
  exact hf.elim (fr.earlierNR _) (fr.extraNR _)

theorem Frame.any (fr : Frame) {n : Name} (positive : 1 ≤ coreFamilyOfName n) :
    fr.actual.any (·.name == n) = fr.earlier.any (·.name == n) := by
  have off : fr.extra.any (·.name == n) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro f hf he
    have z := fr.extraZero f hf
    rw [beq_iff_eq.mp he] at z
    omega
  rw [actual, Array.any_append, off, Bool.or_false]

theorem Frame.find (fr : Frame) {n : Name} (positive : 1 ≤ coreFamilyOfName n) :
    fr.actual.toList.find? (·.name == n) = fr.earlier.toList.find? (·.name == n) := by
  have off : fr.extra.toList.find? (·.name == n) = none := by
    rw [List.find?_eq_none]
    intro f hf he
    have z := fr.extraZero f hf
    rw [beq_iff_eq.mp he] at z
    omega
  rw [actual, Array.toList_append, List.find?_append, off, Option.or_none]

/-- The suffix after the first two optional steps contains only
non-runtime helpers from those steps. -/
structure Prelude (k : Nat) (m : Fir.Wasm.Module) : Prop where
  memory : m.memory = some residentMemory
  helpers : ∀ i, k ≤ i → ∀ hi : i < m.functions.size,
    m.functions[i] = getTagFunction ∨ m.functions[i] = isSharedFunction

variable {m n : Fir.Wasm.Module} {k : Nat}

theorem early_inert {f : Function} (h : f = getTagFunction ∨ f = isSharedFunction) :
    ∀ i ∈ f.body, NoRuntimeOpInstr i := by
  have nr : f.body.all noRuntimeOpBool = true := by
    rcases h with rfl | rfl <;> decide +kernel
  exact fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp nr i hi)

theorem Prelude.suffix (p : Prelude k m) {fs gs : Array Function}
    (eq : m.functions = fs ++ gs) (len : fs.size = k) :
    Inert gs ∧ ∀ f ∈ gs.toList, f.name ≠ name := by
  have members : ∀ f ∈ gs.toList, f = getTagFunction ∨ f = isSharedFunction := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have h := p.helpers (fs.size + i) (by omega) (by rw [eq, Array.size_append]; omega)
    simpa [eq, Array.getElem_append_right] using h
  refine ⟨fun f hf => early_inert (members f hf), ?_⟩
  intro f hf
  rcases members f hf with rfl | rfl <;> decide +kernel

theorem Prelude.runtime (p : Prelude k m) (op : RuntimeOp) (nm : Name) (fn : Function)
    (early : fn = getTagFunction ∨ fn = isSharedFunction)
    (run : rrInternalizeOpUnchecked op nm fn m = .ok n) : Prelude k n := by
  let fs := m.functions.map (rrRewriteRuntimeFn op nm)
  have old : ∀ i, k ≤ i → ∀ hi : i < fs.size,
      fs[i] = getTagFunction ∨ fs[i] = isSharedFunction := by
    intro i le hi
    have him : i < m.functions.size := by simpa [fs] using hi
    have h := p.helpers i le him
    have id := noRuntimeOp_map_runtimeCallMap_id _ (rrRewriteRuntimeInstr op nm)
      (instruction_mapCalls_isRuntimeCallMap _) _ (early_inert h)
    simpa only [fs, Array.getElem_map, rrRewriteRuntimeFn, id] using h
  have shape : n.memory = some residentMemory ∧ (n.functions = fs ∨ n.functions = fs.push fn) := by
    unfold rrInternalizeOpUnchecked at run
    have mem : (residentMemory == residentMemory) = true := by decide +kernel
    simp only [p.memory, mem, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at run
    split at run <;> try cases run
    split at run <;> try cases run
    split at run
    · simp only [Except.ok.injEq] at run
      subst n
      exact ⟨rfl,.inr rfl⟩
    · split at run <;> cases run
      exact ⟨rfl,.inl rfl⟩
  refine ⟨shape.1, ?_⟩
  rcases shape.2 with eq | eq
  · rw [eq]; exact old
  · rw [eq]
    intro i le hi
    by_cases h : i < fs.size
    · rw [Array.getElem_push_lt h]; exact old i le h
    · rw [Array.size_push] at hi
      have : i = fs.size := by omega
      subst i
      simpa using early

theorem mapM_size {α β ε : Type} (fs : Array α) (f : α → Except ε β) (gs : Array β)
    (h : fs.mapM f = .ok gs) : gs.size = fs.size := by
  have aux : ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys → ys.length = xs.length := by
    intro xs
    induction xs with
    | nil => intro ys he; cases he; rfl
    | cons a xs ih =>
      intro ys he
      simp only [List.mapM_cons, Bind.bind, Except.bind] at he
      cases ha : f a with
      | error _ => rw [ha] at he; cases he
      | ok b =>
        rw [ha] at he
        cases hx : xs.mapM f with
        | error _ => rw [hx] at he; cases he
        | ok bs =>
          rw [hx] at he; cases he
          exact congrArg Nat.succ (ih bs hx)
  rw [Array.mapM_eq_mapM_toList] at h
  cases hs : fs.toList.mapM f with
  | error _ => rw [hs] at h; cases h
  | ok ys =>
    rw [hs] at h; cases h
    simpa using aux _ _ hs

theorem pre_getTag (mem : m.memory = some residentMemory)
    (step : rlApplyStep false .getTag m = .ok n) : Prelude m.functions.size n := by
  simp only [rlApplyStep, rlTransform] at step
  cases r : internalizeGetTag m false with
  | error _ => rw [r] at step; cases step
  | ok y =>
    rw [r] at step; cases step
    unfold internalizeGetTag rrInternalizeOpCS at r
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure] at r
    cases t : ResidentCallSite.rewriteModuleFunctions callSiteRewrites m with
    | error _ => rw [t] at r; cases r
    | ok fs =>
      have sz : fs.size = m.functions.size := by
        unfold ResidentCallSite.rewriteModuleFunctions at t
        cases v : ResidentCallSite.validateRewrites callSiteRewrites m with
        | error _ => rw [v] at t; cases t
        | ok _ => rw [v] at t; exact mapM_size _ _ _ t
      rw [t] at r; simp only [Except.mapError] at r
      let q := { m with functions := fs, runtimeOperations := collectRuntimeOps fs }
      have h : Prelude m.functions.size q := ⟨mem, fun i le hi => by
        change i < fs.size at hi
        omega⟩
      cases s : rrInternalizeOpUnchecked .getTag getTagName getTagFunction q with
      | error _ => rw [s] at r; cases r
      | ok _ =>
        rw [s] at r; cases r
        exact h.runtime _ _ _ (.inl rfl) s

theorem Prelude.isShared (p : Prelude k m)
    (step : rlApplyStep false .isShared m = .ok n) : Prelude k n := by
  simp only [rlApplyStep, rlTransform] at step
  cases r : internalizeIsShared m false with
  | error _ => rw [r] at step; cases step
  | ok _ =>
    rw [r] at step; cases step
    unfold internalizeIsShared rrInternalizeOp at r
    simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure] at r
    cases s : rrInternalizeOpUnchecked .isShared isSharedName isSharedFunction m with
    | error _ => rw [s] at r; cases r
    | ok _ =>
      rw [s] at r; cases r
      exact p.runtime _ _ _ (.inr rfl) s

def first (m : Fir.Wasm.Module) : List ResidentLinker.Step :=
  (if m.runtimeOperations.contains .getTag then [.getTag] else []) ++
    (if m.runtimeOperations.contains .isShared then [.isShared] else [])

def last : List ResidentLinker.Step :=
  [.readProjections, .allocator, .closureProjections, .closureMatches, .constructors,
   .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]

theorem steps_append (xs ys : List ResidentLinker.Step) (m : Fir.Wasm.Module) :
    rlApplySteps false (xs ++ ys) m =
      (rlApplySteps false xs m >>= rlApplySteps false ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, rlApplySteps]
    cases rlApplyStep false x m with
    | error _ => rfl
    | ok q => exact ih q

theorem prelude_steps (src : Fir.Wasm.Module) (mem : m.memory = some residentMemory)
    (run : rlApplySteps false (first src) m = .ok n) : Prelude m.functions.size n := by
  unfold first at run
  rw [steps_append] at run
  cases r : rlApplySteps false (if src.runtimeOperations.contains .getTag then [.getTag] else []) m with
  | error _ => rw [r] at run; cases run
  | ok q =>
    have p : Prelude m.functions.size q := by
      split at r
      · simp only [rlApplySteps, Bind.bind, Except.bind, pure, Except.pure] at r
        cases s : rlApplyStep false .getTag m with
        | error _ => rw [s] at r; cases r
        | ok _ => rw [s] at r; cases r; exact pre_getTag mem s
      · cases r; exact ⟨mem, fun _ le hi => by omega⟩
    rw [r] at run
    simp only [Bind.bind, Except.bind] at run
    split at run
    · simp only [rlApplySteps, Bind.bind, Except.bind, pure, Except.pure] at run
      cases s : rlApplyStep false .isShared q with
      | error _ => rw [s] at run; cases run
      | ok _ => rw [s] at run; cases run; exact p.isShared s
    · cases run; exact p

theorem skip (off : ∀ i ∈ m.imports.toList, i.declaration? ≠ some name) :
    rlApplyStep false .getObjTagNatAvailable m = .ok m := by
  have empty : m.imports.filter (·.declaration? == some name) = #[] := by
    rw [Array.filter_eq_empty_iff]
    intro i hi
    simp [off i (Array.mem_toList_iff.mpr hi)]
  unfold rlApplyStep rlTransform internalizeGetObjTagNat
  simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [empty]
  rfl

def put (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with imports := removeImport m.imports name, functions := m.functions.push tagFn }

theorem replace (i : Fir.Wasm.Import)
    (only : m.imports.filter (·.declaration? == some getObjTagNatDeclaration) = #[i])
    (sig : i.signature = getObjTagNatSignature)
    (absent : m.functions.any (·.name == getObjTagNatDeclaration) = false)
    (mem : m.memory = some residentMemory) :
    rlApplyStep false .getObjTagNatAvailable m = .ok (put m) := by
  have ok : ((#[i] : Array Fir.Wasm.Import).size == 1 &&
      (#[i] : Array Fir.Wasm.Import)[0]!.signature == getObjTagNatSignature) = true := by
    rw [getElem!_pos #[i] 0 (by simp)]
    simpa [sig] using signature_beq_refl getObjTagNatSignature
  have memory : (residentMemory == residentMemory) = true := by decide +kernel
  unfold rlApplyStep rlTransform internalizeGetObjTagNat
  simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [only]
  simp only [show (#[i] : Array Fir.Wasm.Import).isEmpty = false from rfl, ok, absent, mem,
    memory, Option.getD_some, Bool.false_eq_true, ↓reduceIte, Except.mapError, put]
  rfl

def remaining (xs : Array Fir.Wasm.Import) : Array Fir.Wasm.Import :=
  removeImport xs name

theorem remaining_iff {xs : Array Fir.Wasm.Import} {i : Fir.Wasm.Import} :
    i ∈ (remaining xs).toList ↔ i ∈ xs.toList ∧ i.declaration? ≠ some name := by
  simp only [remaining, removeImport, Array.toList_filter, List.mem_filter, bne_iff_ne]

theorem remaining_same {xs : Array Fir.Wasm.Import}
    (h : ∀ i ∈ xs.toList, i.declaration? ≠ some name) : remaining xs = xs := by
  unfold remaining removeImport
  apply Array.ext'
  rw [Array.toList_filter, List.filter_eq_self]
  exact fun i hi => bne_iff_ne.mpr (h i hi)

theorem filtered {r xs : Array Fir.Wasm.Import} (h : ∀ i ∈ r.toList, ∃ op, i.key = .runtime op) :
    removeImport (r ++ xs) name = r ++ remaining xs := by
  apply Array.ext'
  simp only [removeImport, remaining, Array.toList_filter, Array.toList_append, List.filter_append]
  congr 1
  apply List.filter_eq_self.mpr
  intro i hi
  obtain ⟨op,eq⟩ := h i hi
  simp [Import.declaration?,eq]

theorem no_import {r xs : Array Fir.Wasm.Import} (h : ∀ i ∈ r.toList, ∃ op, i.key = .runtime op)
    (none : ∀ i ∈ xs.toList, i.declaration? ≠ some name) :
    ∀ i ∈ (r ++ xs).toList, i.declaration? ≠ some name := by
  intro i hi
  rw [Array.toList_append, List.mem_append] at hi
  rcases hi with a | b
  · obtain ⟨op,eq⟩ := h i a
    simp [Import.declaration?,eq]
  · exact none i b

theorem only {r xs : Array Fir.Wasm.Import} (h : ∀ i ∈ r.toList, ∃ op, i.key = .runtime op)
    (v : ValidExtImps xs) (i : Fir.Wasm.Import) (hi : i ∈ xs.toList)
    (decl : i.declaration? = some name) :
    (r ++ xs).filter (·.declaration? == some getObjTagNatDeclaration) = #[i] := by
  have one := imp_filter_single_of_valid { coreMemRefModule with imports := xs } xs
    (by simp [coreMemRefModule]) v name i hi decl
  change xs.filter (·.declaration? == some getObjTagNatDeclaration) = #[i] at one
  rw [Array.filter_append (by rw [Array.size_append]), one]
  have no : r.filter (·.declaration? == some getObjTagNatDeclaration) = #[] := by
    rw [Array.filter_eq_empty_iff]
    intro j hj
    obtain ⟨op,eq⟩ := h j (Array.mem_toList_iff.mpr hj)
    simp [Import.declaration?,eq]
  rw [no, Array.empty_append]

end TagCoverage
end Fir.Compiler.LinkCoverageGeneral
