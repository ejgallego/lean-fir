module

public import FirTalos.Binary.ExternalNamePlan
public import FirTalos.Binary.ExternalWordFresh
public import FirTalos.Binary.RuntimeLayout
public import FirTalos.HostedCacheABI
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.HostedCacheABI

/-!
# External names after the last linker step

The validated module before helper installation still imports each
source external. Validation therefore rules out a local definition of
that name even after cache routing, specialization and tail rewriting.
Only flat helper names can be added after that point.
-/

@[expose] public section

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

open private installPanic_preserves_nonPanic_import from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)
open private lowerExternalImport lower_success_externalImports from FirTalos.HostedCacheABI

private theorem panic_preserves {m out : Fir.Wasm.Module} {n : Name}
    (known : n ∈ externals m)
    (notPanic : ∀ i ∈ m.imports, i.declaration? = some n →
      ResidentPanicReport.isPanicImport i = false)
    (ok : installPanic m = .ok out) : n ∈ externals out := by
  obtain ⟨i, mem, decl⟩ := mem_externals.mp known
  have pure_ : i.operation?.isNone = true := by
    cases key : i.key <;> simp [Import.declaration?, Import.operation?, key] at decl ⊢
  exact mem_externals.mpr
    ⟨i, installPanic_preserves_nonPanic_import ok mem pure_ (notPanic i mem decl), decl⟩

private theorem install_preserves {m out : Fir.Wasm.Module} {n : Name}
    {config : ResidentPanicReport.Config} {d : ResidentPanicReport.Descriptor}
    (known : n ∈ externals m)
    (notPanic : ∀ i ∈ m.imports, i.declaration? = some n →
      ResidentPanicReport.isPanicImport i = false)
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) : n ∈ externals out := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := CompiledAbi.output_same (by assumption)
  have kept := panic_preserves known notPanic (by assumption)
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
of a non-panic external. The initializer table can have arbitrary length. -/
theorem linked_absent {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {config : ResidentPanicReport.Config} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false)
    (all : ∀ s ∈ policy.steps.toList, StepGrows s)
    {n : Name} (known : n ∈ externals m) (hier : ¬ Flat n)
    (notPanic : ∀ i ∈ m.imports, i.declaration? = some n →
      ResidentPanicReport.isPanicImport i = false)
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
  have absent := front_external front (install_preserves known notPanic first)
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

/-- Any non-panic hierarchical external import in `art.source.imports` is absent
from `art.linked.functions`. -/
theorem hierarchical_absent_of_import {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (all : ∀ s ∈ (artifactFrontPolicy art entries).steps.toList, StepGrows s)
    {n : Name} {imp : Fir.Wasm.Import}
    (mem : imp ∈ art.source.imports) (decl : imp.declaration? = some n)
    (hier : ¬ Flat n) (notPanic : ResidentPanicReport.isPanicImport imp = false) :
    ∀ f ∈ art.linked.functions, f.name ≠ n := by
  obtain ⟨_, link⟩ := compiled_link compiled
  have srcValid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
    (compileBinaryArtifact_source compiled)
  have keys := (valid_names srcValid).1
  have keyOf : ∀ {j : Fir.Wasm.Import}, j.declaration? = some n → j.key = .external n := by
    intro j hj; unfold Import.declaration? at hj; split at hj <;> cases hj; assumption
  refine linked_absent (policy := ResidentLinker.closedApplicationAvailablePolicy
    (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName))
    rfl all ?_ hier ?_ link
  · rw [prepare_eq, externals_ren]
    exact mem_externals.mpr ⟨imp, mem, decl⟩
  · intro j jMem jDecl
    rw [prepare_eq, renMod_eq] at jMem
    obtain ⟨k, kMem, rfl⟩ := Array.mem_map.mp jMem
    have kDecl : k.declaration? = some n := by
      simpa [renImport_declaration] using jDecl
    have kKey : k.key = .external n := keyOf kDecl
    have kEq : k = imp := inj_of_nodup (r := (·.key)) keys
      (by simpa using kMem) (by simpa using mem) (kKey.trans (keyOf decl).symm)
    subst kEq
    simpa [renImport, kKey] using notPanic

private theorem filterMapM_some_of_mem {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} (hOk : xs.filterMapM f = .ok ys)
    {x : α} (hx : x ∈ xs) :
    ∃ opt, f x = .ok opt ∧ ∀ y, opt = some y → y ∈ ys := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.filterMapM_cons, bind, Except.bind] at hOk
    cases hFa : f a with
    | error _ => rw [hFa] at hOk; cases hOk
    | ok optA =>
      rw [hFa] at hOk
      cases optA with
      | none =>
        cases hRest : as.filterMapM f with
        | error _ => rw [hRest] at hOk; cases hOk
        | ok rest =>
          rw [hRest] at hOk
          simp only [Except.ok.injEq] at hOk
          cases hOk
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨none, hFa, fun _ hy => by cases hy⟩
          · exact ih hRest hx'
      | some b =>
        cases hRest : as.filterMapM f with
        | error _ => rw [hRest] at hOk; cases hOk
        | ok rest =>
          rw [hRest] at hOk
          simp only [pure, Except.pure, Except.ok.injEq] at hOk
          cases hOk
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨some b, hFa, fun y hy => by cases hy; exact List.mem_cons_self⟩
          · obtain ⟨opt, hFx, hMem⟩ := ih hRest hx'
            exact ⟨opt, hFx, fun y hy => List.mem_cons_of_mem b (hMem y hy)⟩

theorem hierarchical_absent {m : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact m.program entries = .ok art)
    (all : ∀ s ∈ (artifactFrontPolicy art entries).steps.toList, StepGrows s)
    {n : Name} {d : Spec.Decl} {attr : Lean.ExternAttrData}
    (found : m.program.findDecl? n = some d) (ext : d.value = .extern attr)
    (hier : ¬ Flat n) (notPanic : Spec.isPanicCore n attr = false) :
    ∀ f ∈ art.linked.functions, f.name ≠ n := by
  have lower := compileBinaryArtifact_source compiled
  obtain ⟨raw, rawLower, importsEq, _, _, _, _⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lower
  obtain ⟨extImps, extMap, impShape⟩ := lower_success_externalImports rawLower
  have extList : m.program.decls.toList.filterMapM lowerExternalImport = .ok extImps.toList := by
    rw [← Array.toList_filterMapM, extMap]; rfl
  have dMem : d ∈ m.program.decls.toList := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have dName : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
  obtain ⟨opt, hLowD, hInExt⟩ := filterMapM_some_of_mem extList dMem
  have hExtImp : ∃ imp, opt = some imp ∧ Fir.Wasm.externalImport d = .ok imp := by
    unfold lowerExternalImport at hLowD
    rw [ext] at hLowD
    cases hE : Fir.Wasm.externalImport d with
    | error _ => rw [hE] at hLowD; simp [Functor.map, Except.map] at hLowD
    | ok imp =>
      rw [hE] at hLowD
      simp only [Functor.map, Except.map, Except.ok.injEq] at hLowD
      exact ⟨imp, hLowD.symm, rfl⟩
  obtain ⟨imp, hOpt, hImp⟩ := hExtImp
  have impMem : imp ∈ art.source.imports := by
    rw [importsEq, impShape]
    exact Array.mem_append_right _ (Array.mem_toList_iff.mp (hInExt imp hOpt))
  have impFields : imp.declaration? = some n ∧ ResidentPanicReport.isPanicImport imp = false := by
    unfold Fir.Wasm.externalImport at hImp
    dsimp only at hImp
    cases hSig : ({ params := d.params.map (·.type), result := d.type } : Fir.Wasm.ExternalTypes).signature with
    | error _ => simp [hSig, bind, Except.bind] at hImp
    | ok sig =>
      simp only [hSig, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hImp
      cases hImp
      refine ⟨by simp [Import.declaration?, dName], ?_⟩
      apply ResidentPanicReport.isPanicImport_of_nonPanic
      · intro hEq
        simp only [Import.declaration?, dName, Option.some.injEq] at hEq
        subst hEq
        simp [Spec.isPanicCore] at notPanic
        exact notPanic.1 rfl
      · intro types hT
        simp only [Option.some.injEq] at hT
        cases hT
        simp [ext, dName, notPanic]
  exact hierarchical_absent_of_import compiled all impMem impFields.1 hier impFields.2

end FirTalos.Binary.ExternalNames
