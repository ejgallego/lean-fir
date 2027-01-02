module

public import FirTalos.Binary.ClosureFront
public import FirTalos.Binary.ClosureDecls
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.HostedClosureStart

/-! Initial closure globals of a compiled binary, including cached programs. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking
open Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open FirTalos.Linker FirTalos.Binary.HelperStays FirTalos.Binary.CompiledAbi
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyStepsPlanned applyPersistentPlan)
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open Fir.Wasm.Emit.ResidentRuntime (isClosureApplicationOperation)
open private availableClosedApp_split closure_plans applySteps_append_ok applySteps_preAlloc
  probe_runtime_fragment allocator_step_globals closureProjections_step_globals
  from FirTalos.Binary.HostedClosureStart
open FirTalos.Linking (postCacheSteps)
open FirTalos.Linking (midPreCacheSteps)

/-- The nonempty plan probes every live operation, so the projection pass
installs the pair even when the only application operation is a matcher. -/
private theorem projection_decls {pre : List ResidentLinker.Step} {s m : Fir.Wasm.Module}
    (allowed : ∀ t ∈ pre, t = .getTag ∨ t = .isShared ∨
      t = .getObjTagNatAvailable ∨ t = .readProjections)
    (empty : s.globals = #[])
    (used : ∃ t ∈ s.runtimeOperations, isClosureApplicationOperation t = true)
    (plan : applyPersistentPlan (pre ++ [ResidentLinker.Step.allocator, .closureProjections,
      .closureMatches] ++ midPreCacheSteps).toArray s = .ok m) :
    ∃ a b, a.globals[1]? = some closureObjDecl ∧ a.globals[2]? = some closureRemDecl ∧
      applySteps false (.closureMatches :: midPreCacheSteps) a = .ok b ∧ m.globals = b.globals := by
  rcases persistentPlan _ s m plan with ⟨nil, _⟩ | ⟨b, _, run⟩
  · simp at nil
  have steps : applySteps false (pre ++ [.allocator, .closureProjections, .closureMatches] ++
      midPreCacheSteps) (probeModule s) = .ok b := by simpa using run.steps
  rw [List.append_assoc] at steps
  obtain ⟨first, before, steps⟩ := applySteps_append_ok steps
  rw [List.cons_append, applySteps] at steps
  obtain ⟨alloc, allocator, steps⟩ := bind_ok steps
  rw [List.cons_append, applySteps] at steps
  obtain ⟨a, proj, rest⟩ := bind_ok steps
  obtain ⟨globals, _, keep⟩ := applySteps_preAlloc allowed before
  obtain ⟨frontier, _, ops, _⟩ := allocator_step_globals (globals.trans empty) allocator
  obtain ⟨op, mem, isApp⟩ := used
  have live : op ∈ alloc.runtimeOperations := by
    rw [ops]
    exact (keep op isApp mem (probe_runtime_fragment mem)).1
  obtain ⟨i, lt, eq⟩ := Array.mem_iff_getElem.mp live
  have someOp : alloc.runtimeOperations.any isClosureApplicationOperation = true :=
    Array.any_eq_true.mpr ⟨i, lt, by rw [eq]; exact isApp⟩
  rcases (closureProjections_step_globals frontier proj).1 with ⟨_, pair⟩ | ⟨none, _⟩
  · exact ⟨a, b, by rw [pair]; rfl, by rw [pair]; rfl, rest, run.rest.2.2.2.2⟩
  · simp [someOp] at none

private theorem planned_decls {source s x : Fir.Wasm.Module}
    (empty : s.globals = #[])
    (used : ∃ t ∈ s.runtimeOperations, isClosureApplicationOperation t = true)
    (steps : applyStepsPlanned s.functions.size (ResidentLinker.availableCommonSteps source ++
      ResidentLinker.closedApplicationFamilySteps).toList #[] s = .ok x) :
    ClosureDecls x := by
  obtain ⟨pre, allowed, eq⟩ := availableClosedApp_split source
  rw [eq] at steps
  obtain ⟨m, n, z, first, cache, last, tail⟩ := closure_plans allowed steps
  obtain ⟨a, b, obj, rem, rest, eq⟩ := projection_decls allowed empty used first
  have pair : ClosureDecls a := ⟨obj, rem⟩
  have installed : ClosureDecls m := by
    unfold ClosureDecls
    rw [eq]
    exact pair.steps (by simp [midPreCacheSteps]) rest
  have cached : ClosureDecls n :=
    installed.steps (xs := [.cacheSets]) (by simp) (by simp [applySteps, cache, Bind.bind, Except.bind, pure, Except.pure])
  rw [tail]
  change ClosureDecls z
  rcases persistentPlan _ n z last with ⟨_, rfl⟩ | ⟨p, _, run⟩
  · exact cached
  · have probe : ClosureDecls (probeModule n) := cached
    unfold ClosureDecls
    rw [run.rest.2.2.2.2]
    exact probe.steps (by simp [postCacheSteps]) run.steps

/-- Either kind of import forces both zero declarations in the compiled
binary. No hypothesis about the number or liveness of initializers is used. -/
theorem compiled_closure_decls {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {row : Fir.Wasm.Import} {op : RuntimeOp}
    (ok : compileBinaryArtifact program entries = .ok art)
    (mem : row ∈ art.source.imports) (key : row.key = .runtime op)
    (covers : ClosureOps (Renaming.renOp (BinaryNames.reference art.source) op)) :
    ClosureDecls art.linked := by
  obtain ⟨d, link⟩ := compiled_link ok
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨p, report⟩, install, link⟩ := bind_ok link
  dsimp only at link
  obtain ⟨l, linked, link⟩ := bind_ok link
  obtain ⟨out, reserve, link⟩ := bind_ok link
  cases link
  have linked : ResidentLinker.linkModule (artifactFrontPolicy art entries) p = .ok l :=
    mapError_ok linked
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs rfl linked
  have used := closure_front_op ok install front mem key covers
  have gs := (front_rest front).2.trans ((install_rest install).2.trans
    ((FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans
      (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source ok)).2.1))
  have before := planned_decls (source := BinaryNames.prepare art.source) gs used steps
  obtain ⟨ρ, moves, places⟩ := last_places ending
  exact before.ends (d := d) (ρ := ρ) ⟨l, reserve, linkModule_valid rfl linked, moves, places⟩

/-- The initial cells used by both closure operations in a table whose
cache slots were placed by this link. -/
theorem compiled_closure_cells {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {report : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat} {g : Nat}
    (ok : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (floor : FloorLinked (BinaryNames.prepare art.source) art.linked report c ρ)
    (heap : HeapStart art.linked g)
    (used : ∃ row ∈ art.source.imports, ∃ op, row.key = .runtime op ∧
      ClosureOps (Renaming.renOp (BinaryNames.reference art.source) op)) :
    ∃ obj rem, AppSlots art.linked obj rem ∧ obj ≠ rem ∧ obj ≠ g ∧ rem ≠ g ∧
      (∀ i, i < art.source.cacheGlobalCount → ρ i ≠ obj ∧ ρ i ≠ rem) ∧
      ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[obj]? = some (.i32 0) ∧
      ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[rem]? = some (.i32 0) := by
  obtain ⟨_, mem, _, key, covered⟩ := used
  have pair := compiled_closure_decls ok mem key covered
  exact ⟨_, _, ⟨rfl, rfl⟩, closure_cells_at d floor heap pair.1 pair.2⟩

end FirTalos.Linking
