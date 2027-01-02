module

public import FirTalos.Binary.RoutedFront
public import FirTalos.Binary.CompiledEntry
public import FirTalos.Binary.HelperExports
public import FirTalos.Binary.AllocOpsPlaced
public import FirTalos.Binary.CachePlaced
import all Fir.Wasm.Emit.CachedExport
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentRelease
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.Binary.GetTagPlacement
import all FirTalos.ExportRoutingRefinementFresh
import all FirTalos.ExportRoutingRefinementRoute
public import Fir.LeanIR.CoreBodies

/-!
# The layout of the linker over the routed module

The names of the helpers of the linker have one component that starts with `fir_`. No such name
is the name of an evaluator or of a constant of the prepared module. With this the two premises
on names of `compiled_routed_sub` go away, and the rows of the routed prepared module are free
names for the panic report.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Routed

open Lean Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open FirTalos.Binary.HelperExports FirTalos.Linker
open Fir.Compiler.Contract (compileBinaryArtifact compileBinaryArtifact_source BinaryArtifact floorReportBytes)
open FirTalos.Linking (RuntimeOnly)
open Fir.Wasm.Emit.CachedExport (freshEvaluator)
open private boundsFunctions_all_helper from FirTalos.Binary.BinaryPureBridge

/-! ### Names -/

theorem foldl_mkNum (l : List Nat) (b : Name) (a : Nat) :
    ∃ p i, List.foldl Name.mkNum (Name.mkNum b a) l = .num p i := by
  induction l generalizing b a with
  | nil => exact ⟨b, a, rfl⟩
  | cons c l ih => exact ih _ c

theorem evaluateName_ne (x : Name) (s : String) (h : s ≠ "_fir_evaluate") :
    evaluateName x ≠ .str .anonymous s := by
  intro e
  unfold evaluateName at e
  change Name.append x `_fir_evaluate = _ at e
  unfold Name.append at e
  split at e
  · rename_i hb; revert hb; decide
  · generalize extractMacroScopes x = view at e
    obtain ⟨nm, imp, ctx, scopes⟩ := view
    dsimp only at e
    cases scopes with
    | nil =>
      rw [Fir.LeanIR.CoreBodies.macroScopesView_review_nil] at e
      simp only [Name.appendCore] at e
      cases e; exact h rfl
    | cons a l =>
      obtain ⟨base, eq⟩ := Fir.LeanIR.CoreBodies.macroScopesView_review_cons
        (nm.appendCore `_fir_evaluate) imp ctx a l
      rw [eq] at e
      obtain ⟨p, i, f⟩ := foldl_mkNum l _ a
      rw [f] at e; cases e
  · rename_i hb; revert hb; decide
  · simp only [Name.appendCore] at e
    cases e; exact h rfl

/-- A helper name is no evaluator name, with or without a number. -/
theorem helper_plain {n : Name} (h : Helper n) (x : Name) :
    n ≠ evaluateName x ∧ ∀ i, n ≠ .num (evaluateName x) i := by
  obtain ⟨s, rfl, pre⟩ := h
  refine ⟨fun e => evaluateName_ne x s ?_ e.symm, fun i e => by cases e⟩
  rintro rfl
  revert pre; decide

/-- The fresh evaluator name is the preferred name or a numbered one. -/
theorem fresh_form (m : M) (x : Name) :
    freshEvaluator m x = evaluateName x ∨ ∃ i, freshEvaluator m x = .num (evaluateName x) i := by
  rw [fresh_pick]; unfold pick; split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem fresh_not_helper (m : M) (x : Name) : ¬Helper (freshEvaluator m x) := by
  intro h
  rcases fresh_form m x with e | ⟨i, e⟩
  · exact (helper_plain h x).1 e
  · exact (helper_plain h x).2 i e

/-- A name that is no helper name is free for the panic report. -/
theorem free_of_not_helper {n : Name} (h : ¬Helper n) : Free n := by
  refine ⟨fun e => h (e ▸ by helper), fun e => h (e ▸ by helper), fun g inside same => h ?_⟩
  rw [← same]
  exact boundsFunctions_all_helper g inside

theorem fresh_free (m : M) (x : Name) : Free (freshEvaluator m x) := free_of_not_helper (fresh_not_helper m x)

theorem report_plain (d : ResidentPanicReport.Descriptor) :
    Plain [ResidentPanicReport.appendFunction d, ResidentPanicReport.resetFunction d] := by
  intro g h x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact helper_plain (by helper) x
  · exact helper_plain (by helper) x

/-- No constant of the prepared module of a program without external imports is a helper name. -/
theorem prepared_initializer_not_helper {m : M} (valid : validateModule (BinaryNames.prepare m) = .ok ())
    (rt : RuntimeOnly m) {x : Name} (mem : x ∈ (BinaryNames.prepare m).initializers) : ¬Helper x := by
  obtain ⟨s, sig⟩ := Renaming.initializers_known valid x (by simpa using mem)
  have declared := Renaming.declared_of_signature sig
  have none_ : Renaming.externals (BinaryNames.prepare m) = [] := by
    unfold Renaming.externals
    refine List.filterMap_eq_nil_iff.mpr fun i h => ?_
    obtain ⟨op, key⟩ := prepare_runtimeOnly rt i (by simpa using h)
    simp [Import.declaration?, key]
  rw [none_, List.nil_append] at declared
  unfold Renaming.defined at declared
  rw [BinaryNames.prepare_definitions] at declared
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp declared
  exact FirTalos.Binary.CompiledEntry.binaryName_not_helper y

end FirTalos.Routed

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open FirTalos.Linking (RuntimeOnly)
open FirTalos.Binary.HelperExports

/-- **The routed module of the linker has the functions of the routed prepared module**, for
every compiled binary without external imports. -/
theorem compiled_routed {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {R : Mod} (ok : compileBinaryArtifact p entries = .ok art) (rt : RuntimeOnly art.source)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R) :
    ∃ pMod d s Rp, ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) ∧
      Front (artifactFrontPolicy art entries) pMod s ∧
      RoutedOf (artifactFrontPolicy art entries) pMod Rp ∧
      (∀ f ∈ R.functions, f ∈ Rp.functions) ∧ Rp.imports = R.imports ∧
      Rp.initializers = R.initializers := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  refine compiled_routed_sub ok rt routed Routed.report_plain fun x mem inits => ?_
  refine Routed.prepared_initializer_not_helper valid rt inits ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, Array.mem_toList_iff] at mem
  rcases mem with rfl | rfl | mem
  · helper
  · helper
  · simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> helper

end FirTalos.Linker

namespace FirTalos.Routed

open Lean Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open FirTalos.Binary.HelperExports FirTalos.Linker FirTalos.ExportRoutingRefinement
open FirTalos.Linking (RuntimeOnly)
open private freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (freshEvaluator)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private one_internal from FirTalos.ExportRoutingRefinementRoute
open private validated_function_no_y noSelf_list from FirTalos.ExportRoutingRefinementFresh
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

/-! ### The rows of a routed module -/

/-- A request changes nothing or installs one cache read. -/
theorem routeOne_cases {n out : M} {name : Name} (ok : routeOne n name = .ok out) :
    out = n ∨ ∃ i s, i < n.functions.size ∧ out = replace n i s := by
  cases init : n.initializers.findIdx? (· == name) with
  | none =>
    left
    simp [routeOne, init, pure, Except.pure] at ok
    exact ok.symm
  | some slot =>
    cases found : n.functions.findIdx? (·.name == name) with
    | none =>
      left
      simp [routeOne, init, found, pure, Except.pure] at ok
      exact ok.symm
    | some i =>
      obtain ⟨kind, _, _, outEq⟩ := one_internal init found ok
      have e := outEq 0 0
      split at e
      · exact .inl e
      · exact .inr ⟨i, _, (selected found).1, e⟩

/-- What holds of a module and is kept by the installation of a cache read holds after routing. -/
theorem route_induction {P : M → Prop} {m out : M} {names : Array Name} (h0 : P m)
    (step : ∀ n i s, P n → i < n.functions.size → P (replace n i s)) (ok : route m names = .ok out) :
    P out := by
  rw [route, ← Array.foldlM_toList] at ok
  generalize names.toList = l at ok
  induction l generalizing m with
  | nil => cases ok; exact h0
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, rest⟩ := Renaming.ok_bind ok
    refine ih ?_ rest
    rcases routeOne_cases first with rfl | ⟨i, s, hi, rfl⟩
    · exact h0
    · exact step _ i s h0 hi

/-- The three kinds of rows of a routed module over the module `b`: a function of `b`, a cache
read, or a function of `b` under a name that `b` does not declare. -/
inductive Kind (b : M) (g : Function) : Prop
  | base (mem : g ∈ b.functions)
  | load (name : Name) (slot : Nat) (kind : AbiKind) (e : Name) (body : g.body = loadBody name slot kind e)
  | evaluator (f : Function) (mem : f ∈ b.functions) (y : Name)
      (fresh : y ∉ (b.functions.map (·.name) ++ b.imports.filterMap (·.declaration?)).toList)
      (eq : g = { f with name := y })

/-- The invariant of the routing fold. -/
structure Rows (b n : M) : Prop where
  ext : Extends b n
  kind : ∀ g ∈ n.functions, Kind b g
  names : ∀ g ∈ n.functions, ¬Helper g.name

variable {b n : M}

theorem Rows.install (R : Rows b n) {i : Nat} (s : Slot) (hi : i < n.functions.size) :
    Rows b (replace n i s) := by
  have memF : n.functions[i]! ∈ n.functions := by rw [atBang hi]; exact Array.getElem_mem hi
  have mem : ∀ g ∈ (replace n i s).functions, g ∈ n.functions ∨
      g = { n.functions[i]! with locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name) } ∨
      g = { n.functions[i]! with name := freshEvaluator n s.name } := by
    intro g h
    unfold ExportRoutingRefinement.replace at h
    rcases Array.mem_push.mp h with h | h
    · rw [Array.set!_eq_setIfInBounds] at h
      rcases Array.mem_or_eq_of_mem_setIfInBounds h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  have fresh : freshEvaluator n s.name ∉
      (b.functions.map (·.name) ++ b.imports.filterMap (·.declaration?)).toList := by
    intro h
    rw [Array.mem_toList_iff, Array.mem_append] at h
    apply freshEvaluator_not_used n s.name
    rw [Array.mem_append]
    rcases h with h | h
    · left
      obtain ⟨f, fm, fe⟩ := Array.mem_map.mp h
      obtain ⟨j, lt, rfl⟩ := Array.mem_iff_getElem.mp fm
      have lt' : j < n.functions.size := Nat.lt_of_lt_of_le lt R.ext.size
      refine Array.mem_map.mpr ⟨n.functions[j]!, ?_, ?_⟩
      · rw [atBang lt']; exact Array.getElem_mem lt'
      · rw [R.ext.names j lt, atBang lt]; exact fe
    · right; rw [R.ext.imports]; exact h
  refine ⟨R.ext.trans (replace_extends n i s), fun g h => ?_, fun g h => ?_⟩
  · rcases mem g h with h | rfl | rfl
    · exact R.kind g h
    · exact .load _ _ _ _ rfl
    · cases R.kind _ memF with
      | base m0 => exact .evaluator _ m0 _ fresh rfl
      | load name slot kind e body => exact .load name slot kind e body
      | evaluator f m0 y _ eq => exact .evaluator f m0 _ fresh (by rw [eq])
  · rcases mem g h with h | rfl | rfl
    · exact R.names g h
    · exact R.names n.functions[i]! memF
    · exact fresh_not_helper n s.name

/-- Routing keeps the invariant. -/
theorem Rows.route {out : M} {names : Array Name} (R : Rows b n) (ok : route n names = .ok out) : Rows b out :=
  route_induction R (fun _ _ s h hi => h.install s hi) ok

theorem Rows.free (R : Rows b n) : ∀ g ∈ n.functions, Free g.name :=
  fun g h => free_of_not_helper (R.names g h)

theorem Rows.runtimeOnly (R : Rows b n) (rt : RuntimeOnly b) : RuntimeOnly n := by
  intro i h; rw [R.ext.imports] at h; exact rt i h

theorem Rows.emitted (R : Rows b n) (base : ∀ f ∈ b.functions, emitted f.body = true) :
    ∀ g ∈ n.functions, emitted g.body = true := by
  intro g h
  cases R.kind g h with
  | base m0 => exact base g m0
  | load name slot kind e body => rw [body]; simp [loadBody, Linker.emitted, Linker.emittedOne]
  | evaluator f m0 y _ eq => rw [eq]; exact base f m0

theorem Rows.stable (R : Rows b n) (valid : validateModule b = .ok ()) (base : ∀ f ∈ b.functions, TailStable f) :
    ∀ g ∈ n.functions, TailStable g := by
  intro g h
  cases R.kind g h with
  | base m0 => exact base g m0
  | load name slot kind e body =>
    unfold TailStable
    rw [body]
    simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, loadBody]
  | evaluator f m0 y fresh eq =>
    rw [eq]
    exact noSelf_list { f with name := y } f.body
      (validated_function_no_y b f y valid (by simpa using m0) fresh)

theorem Rows.unchanged (R : Rows b n)
    (base : ∀ f ∈ b.functions, ResidentRelease.specializeCheckedDecrementFunction f = f) :
    ∀ g ∈ n.functions, ResidentRelease.specializeCheckedDecrementFunction g = g := by
  intro g h
  cases R.kind g h with
  | base m0 => exact base g m0
  | load name slot kind e body =>
    refine specializeCheckedDecrementFunction_of_noCheckedDec g ?_
    rw [body]
    simp [loadBody, NoCheckedDec, NoCheckedDecInst]
  | evaluator f m0 y _ eq =>
    rw [eq]
    have old := base f m0
    cases f
    simp only [ResidentRelease.specializeCheckedDecrementFunction, Function.mk.injEq, true_and] at old ⊢
    exact old

/-- The rows of the routed prepared module. -/
theorem prepared_rows {m R : M} {names : Array Name}
    (ok : route (BinaryNames.prepare m) names = .ok R) : Rows (BinaryNames.prepare m) R := by
  refine Rows.route ⟨.refl _, fun g h => .base h, fun g h => ?_⟩ ok
  have named : g.name ∈ (BinaryNames.prepare m).functions.toList.map Function.name :=
    List.mem_map.mpr ⟨g, by simpa using h, rfl⟩
  rw [BinaryNames.prepare_definitions] at named
  obtain ⟨y, _, eq⟩ := List.mem_map.mp named
  rw [← eq]
  exact FirTalos.Binary.CompiledEntry.binaryName_not_helper y

end FirTalos.Routed

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind validateModule)
open FirTalos.Linking (RuntimeOnly)
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites applyStepsPlanned)
open FirTalos.Binary
open private compiled_plan getTag_first getTag_mem_of_target clean_before_tail clean_before_specialize
  from FirTalos.Binary.GetTagPlacement

/-! ### The layout and the tag callers over the routed prepared module -/

variable {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact} {R : Mod}

/-- Routed specialization of `layout_of_kept`: discharges `free`, `emitted`, and `closed`
from `CachedExport.route` and `compileBinaryArtifact`. -/
theorem routed_layout_of_kept
    {s : Mod} {c : Code} {ρ : Nat → Nat}
    (ok : compileBinaryArtifact p entries = .ok art)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (through : ∀ f ∈ R.functions, ∃ g ∈ s.functions, Kept keep f g)
    (shape : ∀ f ∈ s.functions, Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Placed c ρ f g))
    (falls : ∀ f ∈ R.functions, ∀ t ∈ targets f.body, ∀ k,
      callIndex? R t = some k → k < R.imports.size → Falls (c t) ∧ c t ≠ []) :
    Layout R art.linked c ρ :=
  let rows := Routed.prepared_rows routed
  layout_of_kept through shape rows.free
    (rows.emitted fun _ mem => Stability.prepared_emitted (compileBinaryArtifact_source ok) mem)
    falls
    (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1

/-- Any routed module whose functions survive the front end up to `Kept keep` has clean
scratch locals at all `.getTag` callers. -/
theorem getTagCallersClean_routed_of_kept
    (ok : compileBinaryArtifact p entries = .ok art)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (through : ∀ {pMod s : Mod} {d : ResidentPanicReport.Descriptor},
      ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) →
      Front (artifactFrontPolicy art entries) pMod s →
      ∀ f ∈ R.functions, ∃ g ∈ s.functions, Kept keep f g) :
    GetTagCallersClean R := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  have rows := Routed.prepared_rows routed
  obtain ⟨p', d', s', out, install, front, plan⟩ := compiled_plan ok
  have keep := through install front
  obtain ⟨_, _, _, validS⟩ := front
  intro f mem calls
  have has : .getTag ∈ (BinaryNames.prepare art.source).runtimeOperations := by
    cases rows.kind f mem with
    | base m0 => exact getTag_mem_of_target valid m0 calls
    | load name slot kind e body =>
      rw [body] at calls
      simp [CachedExport.loadBody, targets, targetsOne] at calls
    | evaluator f0 m0 y _ eq =>
      rw [eq] at calls
      exact getTag_mem_of_target valid m0 calls
  obtain ⟨g, gMem, kept⟩ := keep f mem
  have hit : .runtime .getTag ∈ targets g.body := by
    rw [kept.body, subst_keep]
    exact calls
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries has
  rw [first] at plan
  exact kept.disjoint (getTagCallersClean_of_plan validS plan g gMem hit)

/-- **The layout of the linker over the routed prepared module.** This is `layout_of_runtime_shape`
with `R` as the source and no premise on lazy constants. `unchanged` is the premise of the end
theorem, on the functions of the prepared module. -/
theorem routed_layout {d : ResidentPanicReport.Descriptor} {pMod s : Mod} {c : Code} {ρ : Nat → Nat}
    (ok : compileBinaryArtifact p entries = .ok art) (rt : RuntimeOnly art.source)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (pMod, d))
    (front : Front (artifactFrontPolicy art entries) pMod s)
    (shape : ∀ f ∈ s.functions, Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Placed c ρ f g))
    (unchanged : ∀ f ∈ (BinaryNames.prepare art.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f)
    (falls : ∀ op, (∃ i ∈ (BinaryNames.prepare art.source).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) :
    Layout R art.linked c ρ := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  obtain ⟨pMod', d', _, Rp, install', _, routedOf, sub, imps, _⟩ := compiled_routed ok rt routed
  cases Except.ok.inj (install.symm.trans install')
  have rows := Routed.prepared_rows routed
  have rtR : RuntimeOnly R := rows.runtimeOnly (prepare_runtimeOnly rt)
  have rtRp : RuntimeOnly Rp := fun i h => rtR i (imps ▸ h)
  obtain ⟨Rp', routedOf', through⟩ := front.routed_unchanged
  cases routedOf.unique routedOf'
  refine routed_layout_of_kept ok routed (fun f mem => ?_) shape fun _ _ t _ k idx lt => ?_
  · exact through f (sub f mem)
      (rows.stable valid (fun _ h => Stability.prepared_stable_of_runtimeOnly low rt h) f mem)
      (by
        rw [Binary.RuntimeDecrementBridge.refineFunctionLocals_eq_self_of_no_refinement _
          (Binary.RuntimeDecrementBridge.availableCallSiteRewrites_no_refinement_of_runtimeOnly rtRp _)]
        exact rows.unchanged unchanged f mem)
  · obtain ⟨op, rfl, i, imem, key⟩ := callIndex_lt_imports_of_runtimeOnly rtR idx lt
    exact falls op ⟨i, rows.ext.imports ▸ imem, key⟩

/-- **The callers of the tag reader in the routed prepared module have their scratch locals
apart.** This is `getTagCallersClean_of_compiled` with `R` as the module and no premise on lazy
constants. -/
theorem getTagCallersClean_routed (ok : compileBinaryArtifact p entries = .ok art) (rt : RuntimeOnly art.source)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R) :
    GetTagCallersClean R := by
  obtain ⟨m, low, validPrep, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  obtain ⟨pMod, d, s, out, install, front, plan⟩ := compiled_plan ok
  obtain ⟨pMod', d', _, Rp, install', _, routedOf, sub, imps, _⟩ := compiled_routed ok rt routed
  cases Except.ok.inj (install.symm.trans install')
  have rows := Routed.prepared_rows routed
  have rtR : RuntimeOnly R := rows.runtimeOnly (prepare_runtimeOnly rt)
  have rtRp : RuntimeOnly Rp := fun i h => rtR i (imps ▸ h)
  obtain ⟨Rp', routedOf', general⟩ := front.routed_general
  cases routedOf.unique routedOf'
  obtain ⟨before, choice, incl, _⟩ := general R rtR sub
  obtain ⟨_, _, _, valid⟩ := front
  intro f mem calls
  have has : .getTag ∈ (BinaryNames.prepare art.source).runtimeOperations := by
    cases rows.kind f mem with
    | base m0 => exact getTag_mem_of_target validPrep m0 calls
    | load name slot kind e body =>
      rw [body] at calls
      simp [CachedExport.loadBody, targets, targetsOne] at calls
    | evaluator f0 m0 y _ eq =>
      rw [eq] at calls
      exact getTag_mem_of_target validPrep m0 calls
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries has
  rw [first] at plan
  have clean : GetTagCallersClean before :=
    fun g atG hit => getTagCallersClean_of_plan valid plan g (incl g atG) hit
  have base := clean_before_tail choice clean
  rw [Binary.RuntimeDecrementBridge.frontUserBase_of_runtimeOnly rtRp] at base
  split at base
  · exact clean_before_specialize base f mem calls
  · exact base f mem calls

open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract

/-- The renaming to binary names keeps the kind of each imported operation. -/
theorem prepared_ops {m : Mod}
    (h : ∀ i ∈ m.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) :
    ∀ i ∈ (BinaryNames.prepare m).imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) := by
  rw [Renaming.prepare_eq, Renaming.renMod_eq]
  intro i mem
  obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
  obtain ⟨op, key, one⟩ := h j memJ
  refine ⟨Renaming.renOp (BinaryNames.reference m) op, by rw [Renaming.renImport_key, key], ?_⟩
  rcases one with (non | direct | ⟨fn, ar, fixed, fields, result, rfl⟩) | ⟨n, k, rfl⟩
  · rw [show Renaming.renOp (BinaryNames.reference m) op = op from nonAllocating_operation_fixed _ non]
    exact .inl (.inl non)
  · left; right; left
    rcases direct with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first
      | exact .inl ⟨_, _, _, rfl⟩
      | exact .inr (.inl ⟨_, _, rfl⟩)
      | exact .inr (.inr ⟨_, _, rfl⟩)
  · exact .inl (.inr (.inr ⟨_, _, _, _, _, rfl⟩))
  · exact .inr ⟨_, _, rfl⟩

/-- **The layout over the routed prepared module, from the fields of `CoreCachePlaced`**: the
core operations fall by `falls`, the cache operations by `caches`. -/
theorem routed_layout_ops {d : ResidentPanicReport.Descriptor} {pMod s : Mod} {c : Code} {ρ : Nat → Nat}
    (ok : compileBinaryArtifact p entries = .ok art)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (pMod, d))
    (front : Front (artifactFrontPolicy art entries) pMod s)
    (shape : ∀ f ∈ s.functions, Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Placed c ρ f g))
    (caches : Resolved CacheSets IsCacheSet art.linked c ρ)
    (falls : ∀ op, NonAllocatingOps op ∨ AllocatingOps op → Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [])
    (unchanged : ∀ f ∈ (BinaryNames.prepare art.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f) :
    Layout R art.linked c ρ := by
  have rt : RuntimeOnly art.source := fun i hi => let ⟨op, key, _⟩ := ops i hi; ⟨op, key⟩
  refine routed_layout ok rt routed install front shape unchanged fun op ⟨i, mem, key⟩ => ?_
  obtain ⟨op', key', kind⟩ := prepared_ops ops i mem
  rw [key] at key'
  cases key'
  rcases kind with core | cache
  · exact falls op core
  · rcases caches op cache with same | ⟨f, ⟨_, _, _, _, _, _, _, code⟩, _⟩
    · rw [same]; exact ⟨by simp [Falls, flows, flowsOne], by simp⟩
    · rw [code]; exact ⟨by simp [Falls, flows, flowsOne], by simp⟩

/-- The tag callers of the routed prepared module, from the condition on imports. -/
theorem getTagCallersClean_routed_ops (ok : compileBinaryArtifact p entries = .ok art)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R) :
    GetTagCallersClean R :=
  getTagCallersClean_routed ok (fun i hi => let ⟨op, key, _⟩ := ops i hi; ⟨op, key⟩) routed

end FirTalos.Linker
