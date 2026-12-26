import FirTalos.Binary.RoutedFront
import FirTalos.Binary.CompiledEntry
import FirTalos.Binary.HelperExports

/-!
# The layout of the linker over the routed module

The names of the helpers of the linker have one component that starts with `fir_`. No such name
is the name of an evaluator or of a constant of the prepared module. With this the two premises
on names of `compiled_routed_sub` go away, and the rows of the routed prepared module are free
names for the panic report.
-/

set_option autoImplicit false

namespace FirTalos.Routed

open Lean Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open FirTalos.Binary.HelperExports FirTalos.Linker
open Fir.Compiler.Contract (compileBinaryArtifact compileBinaryArtifact_source BinaryArtifact floorReportBytes)
open FirTalos.Linking (RuntimeOnly)
open private freshEvaluator from Fir.Wasm.Emit.CachedExport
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
  · unfold MacroScopesView.review at e
    generalize extractMacroScopes x = view at e
    obtain ⟨nm, imp, ctx, scopes⟩ := view
    dsimp only at e
    cases scopes with
    | nil =>
      simp only [Name.appendCore] at e
      cases e; exact h rfl
    | cons a l =>
      dsimp only at e
      rw [List.foldl_cons] at e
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
open private routeOne freshEvaluator freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open private one_internal from FirTalos.ExportRoutingRefinementRoute
open private validated_function_no_y noSelf_list from FirTalos.ExportRoutingRefinementFresh
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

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
