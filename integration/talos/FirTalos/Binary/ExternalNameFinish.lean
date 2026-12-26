import FirTalos.Binary.ExternalNamePlan
import FirTalos.Binary.ExternalWordFresh
import FirTalos.Binary.RuntimeLayout
import FirTalos.HostedCacheABI

/-!
# External names after the last linker step

The validated module before helper installation still imports each
source external. Validation therefore rules out a local definition of
that name even after cache routing, specialization and tail rewriting.
Only flat helper names can be added after that point.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open FirTalos.Linker FirTalos.Linking FirTalos.Renaming
open private route_preserves_imports from FirTalos.HostedCacheABI

private theorem specialized {m : Fir.Wasm.Module} {n : Name} (known : n ∈ externals m) :
    n ∈ externals (ResidentRelease.specializeCheckedDecrements m) := by
  obtain ⟨i, mem, decl⟩ := mem_externals.mp known
  have pure_ : i.operation? = none := by
    cases key : i.key <;> simp [Import.declaration?, Import.operation?, key] at decl ⊢
  exact mem_externals.mpr ⟨i, Array.mem_append_right _ (Array.mem_filter.mpr
    ⟨mem, by simp [pure_]⟩), decl⟩

open private installPanic from Fir.Wasm.Emit.ResidentPanicReport

private theorem panic_preserves {m out : Fir.Wasm.Module} {n : Name}
    (known : n ∈ externals m) (hier : ¬ Flat n)
    (ok : installPanic m = .ok out) : n ∈ externals out := by
  obtain ⟨i, mem, decl⟩ := mem_externals.mp known
  have pure_ : i.operation? = none := by
    cases key : i.key <;> simp [Import.declaration?, Import.operation?, key] at decl ⊢
  have other : n ≠ ResidentPanicReport.panicFunction.name := fun h => hier ⟨"panicCore", h⟩
  unfold installPanic at ok
  peel ok
  all_goals cases ok
  all_goals first
    | exact known
    | exact mem_externals.mpr ⟨i, Array.mem_append_right _ (Array.mem_filter.mpr
        ⟨mem, by simp [pure_, decl, other]⟩), decl⟩

private theorem install_preserves {m out : Fir.Wasm.Module} {n : Name}
    {config : ResidentPanicReport.Config} {d : ResidentPanicReport.Descriptor}
    (known : n ∈ externals m) (hier : ¬ Flat n)
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) : n ∈ externals out := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := CompiledAbi.output_same (by assumption)
  have kept := panic_preserves known hier (by assumption)
  exact kept

theorem front_external {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (front : Front policy m out) {n : Name} (known : n ∈ externals m) :
    ∀ g ∈ out.functions, g.name ≠ n := by
  obtain ⟨routed, route, tails, valid⟩ := front
  have imported : n ∈ externals (typed policy routed) := by
    change n ∈ externals routed
    unfold externals
    split at route
    · exact route.symm ▸ known
    · rw [route_preserves_imports m _ routed route]
      exact known
  have pre : n ∈ externals (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed) := by
    split
    · exact specialized imported
    · exact imported
  have final : n ∈ externals out := by
    rcases ResidentLinker.sourceTailCalls_ok tails with rfl | rfl <;> exact pre
  rintro g mem rfl
  exact (List.nodup_append.mp (valid_names valid).2.1).2.2 _ final _
    (List.mem_map_of_mem (Array.mem_toList_iff.mpr mem)) rfl

private theorem end_names {x out : Fir.Wasm.Module}
    (last : x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) :
    Growth x.functions out.functions := by
  rcases last with rfl | ⟨exports, pruned⟩
  · exact .refl _
  obtain ⟨_, _, _, _, _, shape⟩ := prune_shape pruned
  intro g mem
  rw [← Array.mem_toList_iff, shape.functions] at mem
  obtain ⟨f, keep, rfl⟩ := List.mem_map.mp mem
  exact .inl ⟨f, Array.mem_toList_iff.mp (List.mem_filter.mp keep).1, rfl⟩

/-- The linker cannot introduce a hierarchical definition under the name
of an external. The initializer table can have arbitrary length. -/
theorem linked_absent {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {config : ResidentPanicReport.Config} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false)
    (all : ∀ s ∈ policy.steps.toList, StepGrows s)
    {n : Name} (known : n ∈ externals m) (hier : ¬ Flat n)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∀ g ∈ out.functions, g.name ≠ n := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs (by exact plain) linked
  have absent := front_external front (install_preserves known hier first)
  have result : Growth s.functions l.functions :=
    (planned all (by simp) steps).trans (end_names ending)
  intro g mem name
  obtain ⟨h, memH, eq⟩ := reserveRange_names last mem
  rcases installBounds_names memH with bad | ⟨k, memK, same⟩
  · exact hier ⟨"fir_panic_report_append_bounds", name.symm.trans (eq.symm.trans bad)⟩
  · have defn := same.trans (eq.trans name)
    rcases result k memK with ⟨f, there, called⟩ | flat
    · exact absent f there (called.symm.trans defn)
    · exact hier (defn ▸ flat)

theorem hierarchical_absent {m : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact m.program entries = .ok art)
    (all : ∀ s ∈ (artifactFrontPolicy art entries).steps.toList, StepGrows s)
    {n : Name} {d : Spec.Decl} {attr : Lean.ExternAttrData}
    (found : m.program.findDecl? n = some d) (ext : d.value = .extern attr)
    (hier : ¬ Flat n) : ∀ f ∈ art.linked.functions, f.name ≠ n := by
  obtain ⟨_, link⟩ := compiled_link compiled
  refine linked_absent (policy := ResidentLinker.closedApplicationAvailablePolicy
    (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName))
    rfl all ?_ hier link
  rw [prepare_eq, externals_ren, (lowered (compileBinaryArtifact_source compiled)).extern_iff]
  refine ⟨d, Array.mem_of_find?_eq_some found, ?_, attr, ext⟩
  simpa [Program.findDecl?] using Array.find?_some found

end FirTalos.Binary.ExternalNames
