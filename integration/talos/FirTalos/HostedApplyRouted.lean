module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.ExportRoutingRefinementPath
public import FirTalos.ExportRoutingRefinementRoute
public import FirTalos.HostedApplyModule

/-!
# The apply functions after export routing

Export routing adds evaluators with fresh names and changes only constants. So
it keeps the rows of the apply functions, and no evaluator has the name of an
apply function.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.ExportRoutingRefinement
open Fir.Wasm.Emit.CachedExport (freshEvaluator)

/-- Neither this name nor a number below it is the name of an apply function. -/
private def Apart (name : Name) : Prop := name ≠ .str .anonymous "fir_apply" ∧ applyArity? name = none

private theorem Apart.num {name : Name} (apart : Apart name) (k : Nat) : Apart (.num name k) := by
  refine ⟨nofun, ?_⟩
  unfold applyArity?
  split
  · rename_i eq
    cases eq
    exact (apart.1 rfl).elim
  · rfl

private theorem apart_str {parent : Name} {s : String} (ne : s ≠ "fir_apply") : Apart (.str parent s) :=
  ⟨fun eq => ne (Name.str.inj eq).2, rfl⟩

private theorem apart_review (view : MacroScopesView) (apart : Apart view.name) : Apart view.review := by
  obtain ⟨name, imported, ctx, scopes⟩ := view
  have nums : ∀ (scopes : List Nat) (base : Name), Apart base → Apart (scopes.foldl Name.mkNum base) := by
    intro scopes
    induction scopes with
    | nil => exact fun _ h => h
    | cons k _ ih => exact fun base h => ih _ (h.num k)
  cases scopes with
  | nil => rw [Fir.LeanIR.CoreBodies.macroScopesView_review_nil]; exact apart
  | cons scope rest =>
    obtain ⟨parent, eq⟩ :=
      Fir.LeanIR.CoreBodies.macroScopesView_review_hyg name imported ctx scope rest
    rw [eq]
    exact nums (scope :: rest) _ (apart_str (by decide))

private theorem apart_evaluate (name : Name) : Apart (evaluateName name) := by
  have core (a : Name) : Apart (Name.appendCore a `_fir_evaluate) := apart_str (by decide)
  change Apart (Name.append name `_fir_evaluate)
  have plain : (`_fir_evaluate : Name).hasMacroScopes = false := by decide
  unfold Name.append
  split
  · rename_i both; cases plain.symm.trans both
  · exact apart_review _ (core _)
  · rename_i second; cases plain.symm.trans second
  · exact core _

private theorem apart_fresh (m : Fir.Wasm.Module) (name : Name) : Apart (freshEvaluator m name) := by
  unfold freshEvaluator
  dsimp only
  split
  · exact apart_evaluate name
  · exact (apart_evaluate name).num _

/-- The evaluators do not have names of apply functions. -/
theorem plan_apart (m : Fir.Wasm.Module) (entries : Array Name) :
    ∀ j name, m.functions.size ≤ j → (plan m entries).names[j]? = some name → applyArity? name = none := by
  have step (p : Plan) (req : Name)
      (old : m.functions.size ≤ p.names.size ∧
        ∀ j name, m.functions.size ≤ j → p.names[j]? = some name → applyArity? name = none) :
      m.functions.size ≤ (Plan.request m p req).names.size ∧
        ∀ j name, m.functions.size ≤ j → (Plan.request m p req).names[j]? = some name → applyArity? name = none := by
    unfold Plan.request
    simp only [Id.run]
    repeat' first | exact old | split
    refine ⟨by simp only [Plan.install, pure, Array.size_push]; omega, ?_⟩
    intro j name past at_
    simp only [Plan.install, pure, Array.getElem?_push] at at_
    split at at_
    · cases at_; exact (apart_fresh _ _).2
    · exact old.2 j name past at_
  have all : ∀ (names : List Name) (p : Plan),
      (m.functions.size ≤ p.names.size ∧
        ∀ j name, m.functions.size ≤ j → p.names[j]? = some name → applyArity? name = none) →
      ∀ j name, m.functions.size ≤ j → (names.foldl (Plan.request m) p).names[j]? = some name →
        applyArity? name = none := by
    intro names
    induction names with
    | nil => exact fun p old => old.2
    | cons req _ ih => exact fun p old => ih _ (step p req old)
  refine all entries.toList (.empty m) ⟨by simp [Plan.empty], ?_⟩
  intro j name past at_
  rw [Array.getElem?_eq_none (by simpa [Plan.empty] using past)] at at_
  cases at_

/-- Routing keeps a function that is no constant. -/
theorem routed_row {m n : Fir.Wasm.Module} {entries : Array Name} (valid : validateModule m = .ok ())
    (routed : route m entries = .ok n) {idx : Nat} {f : Fir.Wasm.Function} (at_ : m.functions[idx]? = some f)
    (free : f.name ∉ m.initializers) : n.functions[idx]? = some f := by
  have img := (route_image valid routed).1
  have inside : idx < m.functions.size := (Array.getElem?_eq_some_iff.mp at_).1
  have bang : m.functions[idx]! = f := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, at_]; rfl
  have original : (plan m entries).row idx = .original idx := plan_unchanged inside (.inl (bang ▸ free))
  have insideN : idx < n.functions.size := Nat.lt_of_lt_of_le inside img.stable.size
  have row := img.row idx insideN
  rw [original] at row
  have name : n.functions[idx]!.name = f.name := by rw [img.stable.names idx inside, bang]
  rw [Array.getElem?_eq_some_getElem! _ _ insideN, row]
  dsimp only [Row.symbolic]
  rw [bang, name]

/-- **The row of an apply function** after routing. -/
theorem routed_applyRow {mod : Spec.Module} {m n : Fir.Wasm.Module} {entries : Array Name}
    (lowered : lower mod.program = .ok m) (valid : validateModule m = .ok ()) (routed : route m entries = .ok n)
    (noApply : ∀ d ∈ mod.program.decls, applyArity? d.name = none) (k : Nat) :
    findImportTarget? n (.declaration (applyName k)) = none ∧
      ∀ idx, n.functions.findIdx? (·.name == applyName k) = some idx →
        n.functions[idx]? = some (applyFunction mod.program mod.program.decls k) := by
  obtain ⟨noImport, row⟩ := applyRow_of_lower lowered noApply k
  have img := (route_image valid routed).1
  refine ⟨by unfold findImportTarget? at noImport ⊢; rw [img.stable.imports]; exact noImport, ?_⟩
  intro idx found
  obtain ⟨insideN, name, first⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have name : n.functions[idx].name = applyName k := by simpa using name
  have inside : idx < m.functions.size := by
    by_contra past
    have := plan_apart m entries idx (applyName k) (by omega)
      (by rw [img.names, Array.getElem?_map, Array.getElem?_eq_getElem insideN]; exact congrArg some name)
    cases this
  have names : ∀ (j : Nat) (lt : j < m.functions.size),
      (n.functions[j]'(Nat.lt_of_lt_of_le lt img.stable.size)).name = m.functions[j].name := by
    intro j lt
    have := img.stable.names j lt
    rwa [getElem!_pos n.functions j (Nat.lt_of_lt_of_le lt img.stable.size), getElem!_pos m.functions j lt] at this
  have foundM : m.functions.findIdx? (·.name == applyName k) = some idx := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨inside, by simpa [← names idx inside] using name, ?_⟩
    intro j lt
    have := first j lt
    rwa [names j (Nat.lt_trans lt inside)] at this
  refine routed_row valid routed (row idx foundM) fun constant => ?_
  have none_ := (valid_initializer valid constant (i := idx) foundM).1
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, row idx foundM] at none_
  have := congrArg Array.size none_
  simp [applyFunction] at this

/-- **The facts about the apply functions** after routing. -/
theorem applyFacts_of_routed {mod : Spec.Module} {entries : Array Name} {m n : Fir.Wasm.Module} {mid : AdaptedModule}
    (checked : Spec.checkModule .bits32 mod = true) (lowered : lower mod.program = .ok m)
    (valid : validateModule m = .ok ()) (routed : route m entries = .ok n)
    (adapted : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (callee : ∀ decl body, decl ∈ mod.program.decls → decl.value = .code body → decl.params ≠ #[] →
      ∀ ty, ImpureType.ofExpr? decl.type = some ty → ty ≠ .void →
        Nonempty (GeneralInternalFuncEntry mod ⟨n, mid, adapted⟩ (cachedDeclarationNames mod.program) none decl body))
    (noApply : ∀ d ∈ mod.program.decls, applyArity? d.name = none)
    (known : ∀ m, lower mod.program = .ok m → ClosuresResolve m) :
    ApplyFacts mod ⟨n, mid, adapted⟩ (cachedDeclarationNames mod.program) none mod.program.decls := by
  have img := (route_image valid routed).1
  have dispatch : n.closureDispatch = m.closureDispatch := by rw [img.data]
  have descriptors : n.closureDescriptors = m.closureDescriptors := by rw [img.data]
  have ops : n.runtimeOperations = m.runtimeOperations := by rw [img.data]
  have tables : ClosureTables.ofModule n = ClosureTables.ofModule m := by
    simp [ClosureTables.ofModule, dispatch, descriptors, ops]
  exact {
    known := by
      intro f arity fixed ks result used
      rw [tables]
      exact known m lowered f arity fixed ks result (ops ▸ used)
    fits := by
      intro f ks d found packed
      dsimp only at packed
      rw [tables] at packed
      exact ClosureShapes.shape_fits lowered rfl (Spec.checkModule_sound checked).typed.names found packed
    covers := fun found _ => Array.mem_of_find?_eq_some found
    inProgram := fun _ mem => mem
    callee := by
      intro decl body found boxed isCode
      have mem := Array.mem_of_find?_eq_some found
      obtain ⟨ty, _, type, _⟩ := (Spec.checkModule_sound checked).typed.declarations decl mem
      unfold Spec.boxedABI at boxed
      refine callee decl body mem isCode ?_ ty type ?_
      · intro none_
        simp [none_] at boxed
      · rintro rfl
        simp [type, ImpureType.isObjectField] at boxed
    applies := fun {k _} called => applyEntry_of_row (art := ⟨n, mid, adapted⟩)
      (routed_applyRow lowered valid routed noApply k).1 (routed_applyRow lowered valid routed noApply k).2 called }

end FirTalos.HostedSteps
