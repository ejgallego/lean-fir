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
