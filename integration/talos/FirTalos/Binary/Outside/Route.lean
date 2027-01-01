import FirTalos.Binary.JointReserved
import FirTalos.Binary.ReachNames

/-!
# Routing when unused external declarations can have any name

An imported initializer is nullary, so it is in the reachability premise
even if no other declaration calls it. Installing a panic handler changes
the import table but neither the evaluator names nor the cache operations
required by the routed functions.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport Fir.Wasm.Symbol
open FirTalos.Binary FirTalos.Binary.HelperExports FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Linker FirTalos.Routed
open private validatedInitializerParamsEmpty externalImport_params_size from FirTalos.HostedCacheABI
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport
open private collectRuntimeOpsFrom_mono from FirTalos.Binary.CoreHelperStays

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {art : BinaryArtifact}
  {prims : Primitives} {host : TableHost} {E : HelperEntry prims host}

/-- Every external initializer is its own reachable root. -/
theorem initializer_hierarchical (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (calls : SourceFailure.Reaches (E.scope mod) mod entry)
    {n : Name} (init : n ∈ art.source.initializers) (ext : n ∈ Renaming.externals art.source) :
    ¬ ExternalNames.Flat n := by
  obtain ⟨row, mem, decl⟩ := Renaming.mem_externals.mp ext
  have key : row.key = .external n := by
    cases k : row.key <;> simp [Import.declaration?, k] at decl ⊢
    exact decl
  obtain ⟨d, attr, src, value, lowered⟩ := sourceExternal_of_key accepted compiled mem key
  have valid := (compiled_valid compiled).1
  have empty := validatedInitializerParamsEmpty valid (Array.mem_toList_iff.mpr init)
    row.signature (Renaming.signature_external valid mem decl)
  have size := externalImport_params_size lowered
  have noParams : d.params = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    rw [← size]
    simpa [Array.isEmpty] using empty
  exact E.names (calls n ⟨d, src, attr, value⟩ (.inr ⟨n, d, src, noParams, Unrefined.entered_entry⟩))

private theorem initializer_not_helper (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (calls : SourceFailure.Reaches (E.scope mod) mod entry)
    {x : Name} (init : x ∈ (BinaryNames.prepare art.source).initializers) : ¬ Helper x := by
  rw [Renaming.prepare_eq, Renaming.renMod_eq] at init
  obtain ⟨n, mem, rfl⟩ := Array.mem_map.mp init
  unfold BinaryNames.reference
  split
  · exact CompiledEntry.binaryName_not_helper n
  · rename_i missing
    obtain ⟨_, sig⟩ := Renaming.initializers_known (compiled_valid compiled).1 n (Array.mem_toList_iff.mpr mem)
    rcases List.mem_append.mp (Renaming.declared_of_signature sig) with ext | defn
    · rintro ⟨s, eq, _⟩
      exact initializer_hierarchical accepted compiled calls mem ext ⟨s, eq⟩
    · exact (missing defn).elim

open ResidentPanicReport (panicFunction appendFunction resetFunction)

private theorem panic_plain (x : Name) :
    panicFunction.name ≠ evaluateName x ∧ ∀ i, panicFunction.name ≠ .num (evaluateName x) i :=
  ⟨fun h => evaluateName_ne x "panicCore" (by decide) h.symm, fun _ h => by cases h⟩

/-- Deleting the panic import leaves the evaluator stem and its numeric suffixes alone. -/
private theorem panic_pick (xs : List Fir.Wasm.Import) (used : List Name) (x : Name) :
    pick (evaluateName x) (used ++ (xs.filter fun i =>
      i.operation?.isNone && i.declaration? != some panicFunction.name).filterMap (·.declaration?)) =
    pick (evaluateName x) (used ++ xs.filterMap (·.declaration?)) := by
  induction xs generalizing used with
  | nil => rfl
  | cons i xs ih =>
    cases key : i.key with
    | runtime op => simpa [List.filter_cons, Import.operation?, Import.declaration?, key] using ih used
    | external n =>
      by_cases eq : n = panicFunction.name
      · subst n
        have skip := pick_ins (evaluateName x) used [panicFunction.name] (xs.filterMap (·.declaration?)) []
          (by intro y mem; cases List.mem_singleton.mp mem; exact panic_plain x)
        simp only [List.append_nil, List.append_assoc, List.singleton_append] at skip
        simpa [List.filter_cons, Import.operation?, Import.declaration?, key] using (ih used).trans skip.symm
      · simpa [List.filter_cons, Import.operation?, Import.declaration?, key, eq, List.append_assoc]
          using ih (used ++ [n])

private theorem panic_extension {m p : FwModule} (valid : validateModule m = .ok ())
    (run : installPanic m = .ok p) :
    SamePick m p ∧ p.initializers = m.initializers ∧
    (∀ op ∈ m.runtimeOperations, op ∈ p.runtimeOperations) ∧
    ∃ extra, p.functions.toList = m.functions.toList ++ extra ∧
      Routed.Plain extra ∧ ∀ g ∈ extra, g.name ∉ m.initializers := by
  unfold installPanic at run
  cases found : m.imports.find? (·.declaration? == some panicFunction.name) with
  | none =>
    simp [found] at run
    cases run
    exact ⟨fun _ _ => rfl, rfl, fun _ h => h, [], by simp, by simp [Routed.Plain], by simp⟩
  | some i =>
    by_cases sig : i.signature = { params := panicFunction.params.map (·.2), results := panicFunction.results }
    · simp [found, sig] at run
      cases run
      refine ⟨?_, rfl, fun _ h => collectRuntimeOpsFrom_mono h, [panicFunction], by simp,
        ?_, ?_⟩
      · intro used x
        have none_ (ops : Array RuntimeOp) :
            (ops.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro row mem
          obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
          rw [← eq]
          simp [runtimeImport, Import.declaration?]
        simp only [Array.toList_append, List.filterMap_append, none_, List.nil_append, Array.toList_filter]
        exact panic_pick _ _ _
      · intro g mem
        cases List.mem_singleton.mp mem
        exact panic_plain
      · intro g mem init
        cases List.mem_singleton.mp mem
        have empty := validatedInitializerParamsEmpty valid (Array.mem_toList_iff.mpr init)
          i.signature (by simp [Module.callSignature?, found])
        rw [sig] at empty
        simp [panicFunction, Array.isEmpty] at empty
    · simp [found, sig] at run

private theorem install_extension {m p : FwModule} {d : ResidentPanicReport.Descriptor}
    (valid : validateModule m = .ok ()) (quiet : ∀ x ∈ m.initializers, ¬ Helper x)
    {config : ResidentPanicReport.Config} (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    SamePick m p ∧ p.initializers = m.initializers ∧
    (∀ op ∈ m.runtimeOperations, op ∈ p.runtimeOperations) ∧
    ∃ extra, p.functions.toList = m.functions.toList ++ extra ∧
      Routed.Plain extra ∧ ∀ g ∈ extra, g.name ∉ m.initializers := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := CompiledAbi.output_same (by assumption)
  obtain ⟨choice, inits, ops, extra, eq, plain, away⟩ := panic_extension valid (by assumption)
  refine ⟨choice, inits, ops, extra ++ [appendFunction d, resetFunction d], by simp [eq], ?_, ?_⟩
  · intro g mem
    exact (List.mem_append.mp mem).elim (plain g) (report_plain d g)
  · intro g mem init
    rcases List.mem_append.mp mem with old | report
    · exact away g old init
    · apply quiet g.name init
      simp only [List.mem_cons, List.not_mem_nil, or_false] at report
      rcases report with rfl | rfl <;> helper

/-- For screened execution, the only names we must separate from the added functions
are the initializer names. Unselected external declarations need no naming convention. -/
theorem kept_of_reaches (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (calls : SourceFailure.Reaches (E.scope mod) mod entry) {R : FwModule}
    (routed : route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R) :
    KeepsRouted art entries R := by
  intro p s d install front
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate compiled
  cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans low)
  have quiet := fun x mem => initializer_not_helper accepted compiled calls (x := x) mem
  obtain ⟨choice, inits, ops, extra, eq, plain, away⟩ := install_extension valid quiet install
  obtain ⟨Rp, ok, sub, _⟩ := route_extension
    (more := ResidentLinker.allocatorExports.push ResidentPanicReport.resetName)
    choice inits ops eq plain away (by
      intro x mem init
      apply quiet x init
      simp only [Array.mem_push, ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at mem
      rcases mem with (rfl | rfl | rfl | rfl) | rfl <;> helper) routed
  have routedOf : RoutedOf (artifactFrontPolicy art entries) p Rp := by
    show route p ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName) = .ok Rp
    simpa using ok
  obtain ⟨Rp', routedOf', through⟩ := front.routed_unchanged
  cases routedOf.unique routedOf'
  have external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → ExternalDecl mod n := by
    intro i mem n key
    obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
    exact ⟨d, found, attr, ext⟩
  have fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ art.source.functions,
      n ≠ BinaryNames.reference art.source f.name := by
    rintro n ⟨d, found, attr, ext⟩
    exact external_fresh (mod := mod) compiled n d attr found ext
  intro f mem
  exact through f (sub f mem)
    ((prepared_rows routed).stable valid (fun _ h => ExternalStability.prepared_stable_for low external fresh h) f mem)
    (warmUnchanged _ _ R routed p d install Rp routedOf f mem)

end FirTalos.Linking.Joint
