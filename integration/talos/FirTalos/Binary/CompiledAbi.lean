import FirTalos.Binary.CompiledDecode
import FirTalos.ConcreteDeclarationValidation

/-!
# Types of linked functions

The linker keeps each source function at its index, with its name, parameters
and results, and adds helpers after it. Pruning selects functions by name. So
a requested entry has the type that lowering gave to it.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace FirTalos.Binary.CompiledAbi

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open private boundOk from FirTalos.HostedAdapterCoverage
open private list_mapM_getElem? lower_success_has_code_row lower_functions_of_success
  sourceEntryAbi_of_lowerDecl_success from FirTalos.HostedBackend
open private list_filterMapM_mem_of_mem from Fir.Compiler.Coverage
open private residentReportLink_exports_eq from FirTalos.Binary.CompilerExports
open private entry_name_unique resident_prefix from FirTalos.Binary.CompiledDecode
open private rewriteFunctionBatch applyPersistentPlan applyStepsPlanned applyStep transform
  requiresMaterializedBodies checkPostconditions from Fir.Wasm.Emit.ResidentLinker
open private refineFunctionLocalsOnce RefinementState RefinementState.function RefinementState.mk
  from Fir.Wasm.Emit.ResidentCallSite
open private installCacheAwareRewind rewriteFunction from Fir.Wasm.Emit.ResidentCache
open private installPanic validateOutput boundedRewind from Fir.Wasm.Emit.ResidentPanicReport
open private functionShape functionShapeAt from Fir.Wasm.Emit.CachedExport
open private remapFunction from Fir.Wasm.Emit.ResidentDeadCode
open private BinaryNames.rewrite from Fir.Wasm.Emit.BinaryNames

/-- Same name, parameters and results. -/
structure SameHeader (f g : Fir.Wasm.Function) : Prop where
  name : g.name = f.name
  params : g.params = f.params
  results : g.results = f.results

theorem SameHeader.refl (f : Fir.Wasm.Function) : SameHeader f f := ⟨rfl, rfl, rfl⟩

theorem SameHeader.trans {f g h : Fir.Wasm.Function} (a : SameHeader f g) (b : SameHeader g h) :
    SameHeader f h := ⟨b.name.trans a.name, b.params.trans a.params, b.results.trans a.results⟩

/-- Each function of `a` stays at its index in `b`. The cache step replaces
the allocator's rewind function, so that name is excluded. -/
def Kept (a b : Array Fir.Wasm.Function) : Prop :=
  ∀ (i : Nat) (f : Fir.Wasm.Function), a[i]? = some f → f.name ≠ ResidentAllocator.rewindName →
    ∃ g, b[i]? = some g ∧ SameHeader f g

theorem Kept.refl (a : Array Fir.Wasm.Function) : Kept a a := fun _ f at_ _ => ⟨f, at_, .refl f⟩

theorem Kept.trans {a b c : Array Fir.Wasm.Function} (ab : Kept a b) (bc : Kept b c) : Kept a c := by
  intro i f at_ named
  obtain ⟨g, atG, fg⟩ := ab i f at_ named
  obtain ⟨h, atH, gh⟩ := bc i g atG (fg.name ▸ named)
  exact ⟨h, atH, fg.trans gh⟩

theorem Kept.append (a b : Array Fir.Wasm.Function) : Kept a (a ++ b) := by
  intro i f at_ _
  obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp at_
  exact ⟨f, by rw [Array.getElem?_append_left inside]; exact at_, .refl f⟩

theorem Kept.push (a : Array Fir.Wasm.Function) (g : Fir.Wasm.Function) : Kept a (a.push g) := by
  rw [Array.push_eq_append]; exact .append a _

theorem Kept.map (a : Array Fir.Wasm.Function) (φ : Fir.Wasm.Function → Fir.Wasm.Function)
    (same : ∀ f, f.name ≠ ResidentAllocator.rewindName → SameHeader f (φ f)) : Kept a (a.map φ) :=
  fun i f at_ named => ⟨φ f, by simp [at_], same f named⟩

theorem mapM_at {ε : Type} {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    {a b : Array Fir.Wasm.Function} (ok : a.mapM φ = .ok b) :
    a.toList.mapM φ = .ok b.toList := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases h : a.toList.mapM φ with
  | error e => rw [h] at ok; cases ok
  | ok l => rw [h] at ok; cases ok; rfl

theorem Kept.mapM {ε : Type} {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    {a b : Array Fir.Wasm.Function} (ok : a.mapM φ = .ok b)
    (same : ∀ f g, φ f = .ok g → SameHeader f g) : Kept a b := by
  intro i f at_ _
  obtain ⟨g, atG, eq⟩ := list_mapM_getElem? (mapM_at ok) (index := i) (x := f) (by simpa using at_)
  exact ⟨g, by simpa using atG, same f g eq⟩

/-- Take a successful `do` block apart. -/
macro "peel " h:ident : tactic => `(tactic|
  repeat' first
    | contradiction
    | (obtain ⟨_, _, $h⟩ := boundOk $h)
    | split at $h:ident
    | dsimp only at $h:ident)

theorem refineOnce_header (rs : Array ResidentCallSite.Rewrite) (s : RefinementState) :
    SameHeader (RefinementState.function s)
      (RefinementState.function (refineFunctionLocalsOnce rs s)) := ⟨rfl, rfl, rfl⟩

theorem refine_header (rs : Array ResidentCallSite.Rewrite) (f : Fir.Wasm.Function) :
    SameHeader f (ResidentCallSite.refineFunctionLocals rs f) := by
  unfold ResidentCallSite.refineFunctionLocals
  suffices ∀ n s, SameHeader (RefinementState.function s)
      (RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rs n s)) from
    this _ (RefinementState.mk f _)
  intro n
  induction n with
  | zero => intro s; exact .refl _
  | succ n ih =>
    intro s
    rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
    dsimp only
    split
    · exact refineOnce_header rs s
    · exact (refineOnce_header rs s).trans (ih _)

theorem reserve_header {rs : Array ResidentCallSite.Rewrite} {f g : Fir.Wasm.Function}
    (ok : ResidentCallSite.reserveLocals rs f = .ok g) : SameHeader f g := by
  unfold ResidentCallSite.reserveLocals at ok
  obtain ⟨_, _, ok⟩ := boundOk ok
  cases ok
  exact ⟨rfl, rfl, rfl⟩

theorem mapError_ok {ε δ α : Type} {φ : ε → δ} {x : Except ε α} {a : α}
    (ok : x.mapError φ = .ok a) : x = .ok a := by
  cases x with
  | error e => cases ok
  | ok b => cases ok; rfl

theorem batch_header {plan : _} {f g : Fir.Wasm.Function}
    (ok : rewriteFunctionBatch plan f = .ok g) : SameHeader f g := by
  unfold rewriteFunctionBatch at ok
  dsimp only at ok
  obtain ⟨h, reserved, ok⟩ := boundOk ok
  have first := (refine_header _ f).trans (reserve_header (mapError_ok reserved))
  split at ok
  · cases ok; exact first
  · cases ok; exact ⟨first.name, first.params, first.results⟩

theorem persistent_kept {steps : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (ok : applyPersistentPlan steps m = .ok out) : Kept m.functions out.functions := by
  unfold applyPersistentPlan at ok
  peel ok
  all_goals cases ok
  · exact .refl _
  all_goals exact (Kept.mapM (by assumption) fun _ _ => batch_header).trans (.append _ _)

theorem transform_ok {ε : Type} [Repr ε] {label : String} {link : Fir.Wasm.Module → Except ε Fir.Wasm.Module}
    {m out : Fir.Wasm.Module} (ok : transform label link m = .ok out) : link m = .ok out :=
  mapError_ok ok

theorem cacheRewind_kept {m out : Fir.Wasm.Module} {n : Nat}
    (ok : installCacheAwareRewind m n = .ok out) : Kept m.functions out.functions := by
  unfold installCacheAwareRewind at ok
  peel ok
  all_goals
    cases ok
    refine .map _ _ fun f named => ?_
    rw [ite_eq_right (by simpa using named)]
    exact .refl f

theorem cacheSets_kept {m out : Fir.Wasm.Module}
    (ok : ResidentCache.internalizeCacheSets m false = .ok out) : Kept m.functions out.functions := by
  have rewritten : ∀ rs p w, Kept m.functions (m.functions.map (rewriteFunction rs) ++ p ++ w) :=
    fun rs p w => ((Kept.map _ (rewriteFunction rs) fun _ _ => ⟨rfl, rfl, rfl⟩).trans (.append _ p)).trans (.append _ w)
  unfold ResidentCache.internalizeCacheSets at ok
  peel ok
  all_goals cases ok
  all_goals first
    | exact .refl _
    | exact rewritten _ _ _
    | exact (rewritten _ _ _).trans (cacheRewind_kept (by assumption))
    | (rename_i done; cases done; exact rewritten _ _ _)

theorem tailCalls_kept {m : Fir.Wasm.Module} {out : TailCall.Result}
    (ok : TailCall.eliminateDirectSelfCalls m false = .ok out) :
    Kept m.functions out.module.functions := by
  have mapped : out.module.functions =
      m.functions.map fun f => (TailCall.rewriteFunction f).1 := by
    unfold TailCall.eliminateDirectSelfCalls at ok
    cases ok
    exact Fir.Compiler.Coverage.tailCall_fold_function_table m.functions
  rw [mapped]
  refine .map _ _ fun f _ => ?_
  obtain ⟨name, params, results, _⟩ := Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape f
  exact ⟨name, params, results⟩

theorem step_kept {step : ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (materialized : requiresMaterializedBodies step = true)
    (ok : applyStep false step m = .ok out) : Kept m.functions out.functions := by
  cases step <;> try cases materialized
  · unfold applyStep at ok
    exact cacheSets_kept (transform_ok ok)
  all_goals
    unfold applyStep at ok
    peel ok
    all_goals
      cases ok
      exact tailCalls_kept (mapError_ok (by assumption))

theorem steps_kept (steps : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module),
      applyStepsPlanned steps pending m = .ok out → Kept m.functions out.functions := by
  induction steps with
  | nil =>
    intro pending m out ok
    rw [applyStepsPlanned] at ok
    exact persistent_kept ok
  | cons step steps ih =>
    intro pending m out ok
    rw [applyStepsPlanned] at ok
    split at ok
    · next materialized =>
      obtain ⟨a, first, ok⟩ := boundOk ok
      obtain ⟨b, second, ok⟩ := boundOk ok
      exact ((persistent_kept first).trans (step_kept materialized second)).trans (ih _ _ _ ok)
    · exact ih _ _ _ ok

/-! ## Pruning and the complete linker -/

/-- `b` has the functions of `a` whose name is live. -/
def Pruned (a b : Array Fir.Wasm.Function) : Prop :=
  ∃ live : Name → Bool, (∀ f ∈ b, live f.name = true) ∧
    ∀ g ∈ a, live g.name = true → ∃ f ∈ b, SameHeader g f

private theorem mapM_length {ε α β : Type} {φ : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM φ = .ok ys → ys.length = xs.length
  | [], ys, ok => by cases ok; rfl
  | x :: xs, ys, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y, _, ok⟩ := boundOk ok
    obtain ⟨zs, tail, ok⟩ := boundOk ok
    cases ok
    simp [mapM_length tail]

private theorem pruned_of {ε : Type} {a b : Array Fir.Wasm.Function} {live : Name → Bool}
    {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    (ok : (a.filter fun f => live f.name).mapM φ = .ok b)
    (same : ∀ f g, φ f = .ok g → SameHeader f g) : Pruned a b := by
  have rows := mapM_at ok
  refine ⟨live, fun g member => ?_, fun f member alive => ?_⟩
  · obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    have len := mapM_length rows
    have inside' : i < (a.filter fun f => live f.name).size := by
      have : b.size = (a.filter fun f => live f.name).size := by simpa only [Array.length_toList] using len
      exact this ▸ inside
    obtain ⟨h, atH, eq⟩ := list_mapM_getElem? rows (index := i)
      (x := (a.filter fun f => live f.name)[i])
      (by rw [Array.getElem?_toList]; exact Array.getElem?_eq_getElem inside')
    have : h = b[i] := by simpa [inside] using atH.symm
    subst this
    rw [(same _ _ eq).name]
    exact (Array.mem_filter.mp (Array.getElem_mem inside')).2
  · have kept : f ∈ a.filter fun f => live f.name := Array.mem_filter.mpr ⟨member, alive⟩
    obtain ⟨i, inside, eq⟩ := Array.mem_iff_getElem.mp kept
    obtain ⟨h, atH, ran⟩ := list_mapM_getElem? rows (index := i) (x := f)
      (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem inside, eq])
    exact ⟨h, Array.mem_of_getElem? (by simpa using atH), same _ _ ran⟩

theorem prune_pruned {m out : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    Pruned m.functions out.functions := by
  unfold ResidentDeadCode.pruneToExports ResidentDeadCode.prune at ok
  peel ok
  all_goals
    cases ok
    refine pruned_of (by assumption) fun f g eq => ?_
    unfold remapFunction at eq
    obtain ⟨_, _, eq⟩ := boundOk eq
    cases eq
    exact ⟨rfl, rfl, rfl⟩

theorem postconditions_ok {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    {exports : Array Name} (public_ : policy.publicExports = some exports)
    (ok : checkPostconditions policy m = .ok ()) :
    Fir.Wasm.validateModule m = .ok () ∧ m.exports = exports := by
  unfold checkPostconditions at ok
  rw [public_] at ok
  peel ok
  all_goals (refine ⟨by assumption, ?_⟩; simp_all)

theorem route_kept {m out : Fir.Wasm.Module} {exports : Array Name}
    (ok : CachedExport.route m exports = .ok out) : Kept m.functions out.functions := by
  intro i f at_ _
  obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp at_
  have same := CachedExport.route_preserves_functionShape m exports i out ok inside
  unfold functionShapeAt at same
  rw [at_] at same
  cases found : out.functions[i]? with
  | none => simp [found] at same
  | some g =>
    simp only [found, Option.map_some, Option.some.injEq, functionShape, Prod.mk.injEq] at same
    exact ⟨g, rfl, same.1, same.2.1, same.2.2⟩

/-- The linker keeps each input function, adds functions and then prunes. -/
theorem linkModule_keeps {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {exports : Array Name} (public_ : policy.publicExports = some exports)
    (once : policy.validateEachStep = false)
    (ok : ResidentLinker.linkModule policy m = .ok out) :
    ∃ mid : Array Fir.Wasm.Function, Kept m.functions mid ∧ Pruned mid out.functions ∧
      Fir.Wasm.validateModule out = .ok () ∧ out.exports = exports := by
  unfold ResidentLinker.linkModule at ok
  simp only [public_, once] at ok
  peel ok
  all_goals try contradiction
  all_goals
    cases ok
    refine ⟨_, ?_, prune_pruned (transform_ok (by assumption)),
      postconditions_ok public_ (by assumption)⟩
    refine Kept.trans ?_ (steps_kept _ _ _ _ (by assumption))
    refine (route_kept (mapError_ok (by assumption))).trans ?_
    split
    · exact (Kept.map _ (ResidentCallSite.refineFunctionLocals _) fun f _ =>
        refine_header _ f).trans (.map _ _ fun f _ => ⟨rfl, rfl, rfl⟩)
    · exact Kept.map _ (ResidentCallSite.refineFunctionLocals _) fun f _ => refine_header _ f

theorem output_same {m out : Fir.Wasm.Module} (ok : validateOutput m = .ok out) :
    out = m ∧ Fir.Wasm.validateModule m = .ok () := by
  unfold validateOutput at ok
  cases valid : Fir.Wasm.validateModule m with
  | error e => rw [valid] at ok; cases ok
  | ok _ => rw [valid] at ok; cases ok; exact ⟨rfl, rfl⟩

theorem panic_kept {m out : Fir.Wasm.Module} (ok : installPanic m = .ok out) :
    Kept m.functions out.functions := by
  unfold installPanic at ok
  peel ok
  all_goals cases ok
  all_goals first | exact .refl _ | exact .push _ _

theorem install_kept {config : ResidentPanicReport.Config} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor}
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) :
    Kept m.functions out.functions := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  all_goals
    cases ok
    obtain ⟨rfl, _⟩ := output_same (by assumption)
    exact (panic_kept (by assumption)).trans (.append _ _)

theorem SameHeader.symm {f g : Fir.Wasm.Function} (h : SameHeader f g) : SameHeader g f :=
  ⟨h.name.symm, h.params.symm, h.results.symm⟩

private theorem fvar_eq {x y : Lean.FVarId} (h : (x == y) = true) : x = y := by
  cases x; cases y; exact congrArg _ (eq_of_beq h)

private theorem kind_eq {x y : AbiKind} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

private theorem beq_header {f g : Fir.Wasm.Function} (h : (f == g) = true) : SameHeader g f := by
  have : LawfulBEq Lean.FVarId :=
    { eq_of_beq := fvar_eq, rfl := fun {x} => beq_self_eq_true x.name }
  have : LawfulBEq AbiKind := { eq_of_beq := kind_eq, rfl := fun {x} => by cases x <;> rfl }
  cases f; cases g
  simp only [BEq.beq, instBEqFunction.beq, Bool.and_eq_true] at h
  exact ⟨eq_of_beq (α := Name) h.1, eq_of_beq (α := Array (Lean.FVarId × AbiKind)) h.2.1,
    eq_of_beq (α := Array AbiKind) h.2.2.1⟩

/-- Every function of `b` other than the bounds reporter has its name in `a`. -/
def Named (a b : Array Fir.Wasm.Function) : Prop :=
  ∀ g ∈ b, g.name = ResidentPanicReport.appendBoundsName ∨ ∃ f ∈ a, f.name = g.name

private theorem Named.map (a : Array Fir.Wasm.Function) (φ : Fir.Wasm.Function → Fir.Wasm.Function)
    (same : ∀ f, SameHeader f (φ f)) : Named a (a.map φ) := by
  intro g member
  obtain ⟨f, inside, rfl⟩ := Array.mem_map.mp member
  exact .inr ⟨f, inside, (same f).name.symm⟩

private theorem reporting_header : ∀ p ∈ (ResidentArray.boundsFunctions.zip
    (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).toList,
    SameHeader p.1 p.2 := by
  intro p member
  simp only [ResidentArray.boundsFunctions, Array.toList_zip] at member
  simp at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem bounds_kept (d : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    Kept m.functions (ResidentPanicReport.installBounds d m).functions ∧
      Named m.functions (ResidentPanicReport.installBounds d m).functions := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split
  · exact ⟨.refl _, fun g member => .inr ⟨g, member, rfl⟩⟩
  · have same : ∀ f, SameHeader f (match (ResidentArray.boundsFunctions.zip
        (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == f) with
        | some (_, reporting) => reporting
        | none => f) := by
      intro f
      split
      · next form reporting found =>
        have eq := Array.find?_some found
        have member := reporting_header _ (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
        exact (beq_header eq).trans member
      · exact .refl f
    refine ⟨(Kept.map _ _ fun f _ => same f).trans (.push _ _), fun g member => ?_⟩
    rcases Array.mem_push.mp member with old | rfl
    · exact Named.map _ _ same g old
    · exact .inl rfl

theorem reserve_kept {d : ResidentPanicReport.Descriptor} {m out : Fir.Wasm.Module}
    (ok : ResidentPanicReport.reserveRange d m = .ok out) :
    Kept m.functions out.functions ∧ Named m.functions out.functions := by
  unfold ResidentPanicReport.reserveRange at ok
  peel ok
  all_goals
    cases ok
    refine (fun same => ⟨.map _ _ fun f _ => same f, .map _ _ same⟩ : (∀ f, SameHeader f _) → _) ?_
    intro f
    split
    · unfold boundedRewind; split <;> exact ⟨rfl, rfl, rfl⟩
    · exact .refl f

/-- Each function keeps its type when the pipeline renames it. -/
theorem prepare_at {m : Fir.Wasm.Module} {i : Nat} {f : Fir.Wasm.Function}
    (at_ : m.functions[i]? = some f) :
    ∃ g, (BinaryNames.prepare m).functions[i]? = some g ∧
      g.name = Fir.Wasm.Symbol.binaryName f.name ∧ g.params = f.params ∧ g.results = f.results := by
  have names := congrArg (·[i]?) (BinaryNames.prepare_definitions m)
  simp only [List.getElem?_map, Array.getElem?_toList, at_, Option.map_some] at names
  have shape : ((BinaryNames.prepare m).functions[i]?).map (fun g => (g.params, g.results)) =
      some (f.params, f.results) := by
    unfold BinaryNames.prepare
    dsimp only
    split
    · simp [at_]
    · simp [BinaryNames.rewrite, at_]
  cases found : (BinaryNames.prepare m).functions[i]? with
  | none => simp [found] at names
  | some g =>
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at names shape
    exact ⟨g, rfl, names, shape.1, shape.2⟩

/-! ## Compiled entries -/

private theorem unique_name {m : Fir.Wasm.Module} (valid : Fir.Wasm.validateModule m = .ok ())
    {f g : Fir.Wasm.Function} (hf : f ∈ m.functions) (hg : g ∈ m.functions)
    (same : f.name = g.name) : f = g :=
  List.inj_on_of_nodup_map
    (List.nodup_append.mp (FirTalos.Concrete.declarationNames_nodup_of_validateModule valid)).2.1
    (Array.mem_toList_iff.mpr hf) (Array.mem_toList_iff.mpr hg) same

/-- The linked function with the name of a source definition has its type. -/
theorem linked_type {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {exports : Array Name}
    (public_ : policy.publicExports = some exports) (once : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d))
    (valid : Fir.Wasm.validateModule out = .ok ())
    {f g : Fir.Wasm.Function} (hf : f ∈ m.functions) (hg : g ∈ out.functions)
    (same : g.name = f.name) (rewind : f.name ≠ ResidentAllocator.rewindName)
    (bounds : f.name ≠ ResidentPanicReport.appendBoundsName) : SameHeader f g := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨installed, d'⟩, install, ok⟩ := boundOk ok
  dsimp only at ok
  obtain ⟨linked, link, ok⟩ := boundOk ok
  obtain ⟨reserved, reserve, ok⟩ := boundOk ok
  cases ok
  have linkedOk := mapError_ok link
  obtain ⟨mid, kept, ⟨live, alive, pruned⟩, linkedValid, _⟩ :=
    linkModule_keeps (exports := exports.push ResidentPanicReport.resetName)
      (by simp [public_]) (by exact once) linkedOk
  obtain ⟨boundsKept, boundsNamed⟩ := bounds_kept d linked
  obtain ⟨reserveKept, reserveNamed⟩ := reserve_kept reserve
  -- `f` reaches the module before pruning.
  obtain ⟨i, inside, at_⟩ := Array.mem_iff_getElem.mp hf
  obtain ⟨before, atBefore, first⟩ := ((install_kept install).trans kept) i f
    (by rw [← at_]; exact Array.getElem?_eq_getElem inside) rewind
  -- `g` comes from a linked function of the same name.
  obtain ⟨h, inLinked, named⟩ : ∃ h ∈ linked.functions, h.name = g.name := by
    rcases reserveNamed g hg with bad | ⟨x, hx, eq⟩
    · exact absurd (same.symm.trans bad) bounds
    · rcases boundsNamed x hx with bad | ⟨h, hh, eq'⟩
      · exact absurd (same.symm.trans (eq.symm.trans bad)) bounds
      · exact ⟨h, hh, eq'.trans eq⟩
  -- Pruning kept both under that name.
  obtain ⟨h', inLinked', second⟩ := pruned before (Array.mem_of_getElem? atBefore)
    (by rw [first.name, ← same, ← named]; exact alive h inLinked)
  have eq : h' = h := unique_name linkedValid inLinked' inLinked
    (by rw [second.name, first.name, named, same])
  subst eq
  obtain ⟨j, insideJ, atJ⟩ := Array.mem_iff_getElem.mp inLinked
  obtain ⟨g', atG, third⟩ := (boundsKept.trans reserveKept) j h'
    (by rw [← atJ]; exact Array.getElem?_eq_getElem insideJ) (by rw [named, same]; exact rewind)
  have eq : g' = g := unique_name valid (Array.mem_of_getElem? atG) hg (third.name.trans named)
  subst eq
  exact (first.trans second).trans third

/-- A requested entry of a compiled binary has the type of its lowered function. -/
theorem entry_type {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {bytes : ByteArray} {lowered : Fir.Wasm.Module}
    (lowering : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes)
    (size : bytes.size ≤ CompiledDecode.maxBytes)
    {f : Fir.Wasm.Function} (hf : f ∈ lowered.functions) (requested : f.name ∈ entries) :
    ∃ i, CompiledDecode.typedExportLookup bytes (Fir.Wasm.Symbol.binaryName f.name) =
      some (i, FirTalos.symbolicFunctionAbi f) := by
  unfold Fir.Compiler.Contract.compileBinary at success
  rw [lowering] at success
  obtain ⟨_, eq, success⟩ := boundOk success
  cases eq
  dsimp only at success
  obtain ⟨⟨linked, d⟩, link, success⟩ := boundOk success
  replace link := mapError_ok link
  have encoded : Fir.Wasm.Emit.encode linked = .ok bytes := by
    peel success
    all_goals exact mapError_ok success
  have valid := CompilerImports.encode_success_valid linked bytes encoded
  have closed := CompilerImports.residentReportLink_imports_empty_of_zero _ _ _ _ _
    (by simp [ResidentLinker.closedApplicationAvailablePolicy]) link
  have hasMemory := CompilerImports.residentReportLink_hasMemory _ _ _ _ _ link
  have exports := residentReportLink_exports_eq _ _ _ _ _ _ rfl link
  obtain ⟨rows, decoded, decodes⟩ := CompiledDecode.decodes_of_encoded closed hasMemory encoded size
  obtain ⟨i, g, atG, named, found⟩ := CompiledDecode.entry_resolves_in decodes exports requested
  obtain ⟨k, inside, atF⟩ := Array.mem_iff_getElem.mp hf
  obtain ⟨p, atP, pName, pParams, pResults⟩ :=
    prepare_at (m := lowered) (f := f) (by rw [← atF]; exact Array.getElem?_eq_getElem inside)
  have apart := CompiledDecode.binaryName_ne_replaced f.name
  have header := linked_type rfl rfl link valid (Array.mem_of_getElem? atP)
    (Array.mem_of_getElem? atG) (named.trans pName.symm) (pName ▸ apart.1) (pName ▸ apart.2)
  refine ⟨i, found.trans ?_⟩
  simp only [FirTalos.symbolicFunctionAbi, header.params, header.results, pParams, pResults]

/-- Only requested entries resolve. -/
theorem requested_of_resolved {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {bytes : ByteArray} {entry : Name} {found : Nat × FirTalos.HostedAbi}
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes)
    (size : bytes.size ≤ CompiledDecode.maxBytes)
    (resolved : CompiledDecode.typedExportLookup bytes (Fir.Wasm.Symbol.binaryName entry) =
      some found) : entry ∈ entries := by
  obtain ⟨source, _, closed, hasMemory, exports, encoded⟩ :=
    CompilerExports.compileBinary_success_has_linked_output _ _ _ success
  obtain ⟨rows, decoded, d⟩ := CompiledDecode.decodes_of_encoded closed hasMemory encoded size
  unfold CompiledDecode.typedExportLookup at resolved
  simp only [d.parsed, Except.toOption, Option.bind_eq_bind, Option.bind_some] at resolved
  obtain ⟨index, at_, _⟩ := Option.bind_eq_some_iff.mp resolved
  unfold Wasm.Module.findExport at at_
  obtain ⟨row, hit, _⟩ := Option.map_eq_some_iff.mp at_
  have named := List.find?_some hit
  have member := List.mem_of_find?_eq_some hit
  rw [d.layout.exports] at member
  obtain ⟨n, inExports, made⟩ := List.mem_filterMap.mp member
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
  have spelled : n.toString = (Fir.Wasm.Symbol.binaryName entry).toString := by simpa using named
  have eq := entry_name_unique (exports ▸ inExports) spelled
  subst eq
  rw [exports] at inExports
  simp only [Array.toList_push, Array.toList_append, Array.toList_map, List.append_assoc,
    List.mem_append, List.mem_map] at inExports
  rcases inExports with ⟨e, he, same⟩ | helper
  · rw [← Fir.Wasm.Symbol.binaryName_inj (congrArg Lean.Name.toString same)]
    exact Array.mem_toList_iff.mp he
  · have := resident_prefix _ (by simpa using helper)
    rw [(Fir.Wasm.Symbol.binaryName_separate entry).2] at this
    cases this

/-- `TargetModel.abi` for binaries, for an entry with a body in a binary of at
most 256 MiB: its export has the type of its declaration. -/
theorem binary_abi {module : Fir.LeanIR.Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : Fir.Compiler.CompiledArtifact (Fir.Compiler.Contract.binaryBackend
      CompiledDecode.typedExportLookup) module.program entries entry)
    (checked : Fir.LeanIR.Spec.checkModule .bits32 module)
    (defined : ∃ d ∈ module.program.decls, d.name = entry ∧ ∃ code, d.value = .code code)
    (size : (show ByteArray from artifact.artifact).size ≤ CompiledDecode.maxBytes) :
    FirTalos.HostedAbiMatches artifact.abi module entry := by
  obtain ⟨d, member, named, code, isCode⟩ := defined
  have success : Fir.Compiler.Contract.compileBinary module.program entries =
      .ok (show ByteArray from artifact.artifact) := by
    obtain ⟨bytes, ok, rest⟩ := boundOk artifact.compiled
    split at rest
    · cases rest; exact ok
    · cases rest
  have requested := requested_of_resolved success size artifact.exported
  cases lowering : Fir.Compiler.Contract.lowerWithTailCalls module.program with
  | error e =>
    unfold Fir.Compiler.Contract.compileBinary at success
    rw [lowering] at success
    cases success
  | ok lowered =>
    obtain ⟨raw, rawOk, _, _, _, _, functions⟩ :=
      Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowering
    obtain ⟨f, row⟩ := lower_success_has_code_row rawOk member isCode
    have source := sourceEntryAbi_of_lowerDecl_success checked member named isCode row
    have inRaw : f ∈ raw.functions := by
      have rows : List.filterMapM (Fir.Wasm.lowerDecl module.program
          (Fir.Wasm.cachedDeclarationNames module.program)) module.program.decls.toList =
            .ok raw.functions.toList := by
        rw [← Array.toList_filterMapM, lower_functions_of_success rawOk]
        rfl
      exact Array.mem_toList_iff.mp
        (list_filterMapM_mem_of_mem rows (Array.mem_toList_iff.mpr member) row)
    obtain ⟨name, params, results, _⟩ := Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape f
    obtain ⟨_, _, _, _, fName, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_signature isCode row
    have isEntry := name.trans (fName.trans named)
    obtain ⟨i, found⟩ := entry_type lowering success size
      (f := (TailCall.rewriteFunction f).1)
      (by rw [functions]; exact Array.mem_map_of_mem inRaw) (isEntry ▸ requested)
    rw [isEntry] at found
    have eq := congrArg Prod.snd (Option.some.inj (artifact.exported.symm.trans found))
    refine source.trans (congrArg some ?_)
    refine Eq.trans ?_ eq.symm
    simp only [FirTalos.symbolicFunctionAbi, params, results]

end FirTalos.Binary.CompiledAbi
