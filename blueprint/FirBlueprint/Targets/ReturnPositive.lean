import FirBlueprint.Targets.UnifiedReuseClosureExtension

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProjectionExample

open private parameter bindLet declaration
  from FirBlueprint.Targets.ReuseFragmentAcceptance
open private validationExternals from Fir.Validation.LCNF
open private nat from FirBlueprint.Targets.ReuseFragmentPreservation
open private compilationEquations released releasedHeader
  from FirBlueprint.Targets.UnifiedReuseClosureExtension

def projectionEntry : Name := .num .anonymous 6
def projectionCallee : Name := .num .anonymous 7

private def projectionCalleeDecl : LCNF.Decl .impure :=
  declaration projectionCallee
    #[parameter `captured, parameter `unused]
    (.code (.return ⟨`captured⟩))

private def projectionDecl : LCNF.Decl .impure :=
  declaration projectionEntry #[parameter `input] (.code <|
    bindLet `closure (.pap projectionCallee #[.fvar ⟨`input⟩]) <|
    bindLet `answer (.fvar ⟨`closure⟩ #[.fvar ⟨`input⟩]) <|
    .return ⟨`answer⟩)

def projectionProgram : ImpureProgram := ⟨#[projectionCalleeDecl, projectionDecl]⟩

def projectionFinal : RuntimeState :=
  { heap := [(0, released (semanticClosureCell projectionCallee 2 #[nat 2]))]
    nextLocation := 1 }

private def projectionEnd : Nat :=
  heapBase + (ClosureLayout.ofCaptures #[.tobject]).allocationBytes

def projectionStore (symbolic : Fir.Wasm.Module) (wasm : Wasm.Module) : Wasm.Store Host :=
  replaceHeap (initialStore symbolic wasm unifiedProvider)
    { memory := Array.replicate projectionEnd 0 }

private def closureAddr : Word32 := Word32.ofUInt32 1024

private structure ProjectionWasmPost (final : Wasm.Store Host) (values : List Wasm.Value) : Prop where
  returned : values = [.i32 5]
  clear : final.host.failure? = none
  cursor : final.host.runtime.heap.heapCursor = projectionEnd
  size : final.host.runtime.heap.memory.size = projectionEnd
  closure : Header.read final.host.runtime.heap.memory closureAddr = .ok (releasedHeader 40)
  globals : final.host.runtime.globals = ConcreteGlobals.declare []
  world : final.host.runtime.world = 0
  trace : final.host.runtime.trace = #[]

private def projectionWitness (final : Wasm.Store Host) : RefinementWitness :=
  (initialWitness final.host.closureDispatch final.host.closureDescriptors)
    |>.bindClosure 0 closureAddr projectionCallee 2 #[.tobject]

private theorem projectionLocation {final : Wasm.Store Host} {location : Location} {address : Word32}
    (found : (projectionWitness final).locations.lookup? location = some address) :
    location = 0 ∧ address = closureAddr := by
  simp only [projectionWitness, initialWitness, RefinementWitness.bindClosure,
    LocationMap.lookup?] at found
  split at found
  · exact ⟨Eq.symm (by assumption), Option.some.inj found |>.symm⟩
  · contradiction

private theorem projectionDescriptor {final : Wasm.Store Host} {address : Word32}
    {descriptor : AllocationDescriptor}
    (found : (projectionWitness final).descriptors.lookup? address = some descriptor) :
    address = closureAddr := by
  simp only [projectionWitness, initialWitness, RefinementWitness.bindClosure,
    DescriptorMap.lookup?] at found
  have same {a b : Word32} (eq : a.value = b.value) : a = b := by
    cases a
    cases b
    cases eq
    rfl
  split at found
  · exact (same (by assumption)).symm
  · contradiction

private theorem projectionCellIndex {location : Location} {cell : HeapCell}
    (found : findCell? projectionFinal.heap location = some cell) : location < 1 := by
  by_cases zero : location = 0
  · subst location
    decide
  simp [projectionFinal, findCell?, Ne.symm zero] at found

private theorem projectionHeader {final : Wasm.Store Host} {values : List Wasm.Value}
    (post : ProjectionWasmPost final values) :
    ∃ header, Header.read final.host.runtime.heap.memory closureAddr = .ok header ∧
      closureAddr.classify = .heap ∧
      header = releasedHeader 40 ∧
      headerBytes ≤ header.allocationBytes.toNat ∧
      header.allocationBytes.toNat % target.heapAlignment = 0 ∧
      closureAddr.value + header.allocationBytes.toNat ≤ final.host.runtime.heap.heapCursor :=
  ⟨_, post.closure, rfl, rfl, by decide, rfl, post.cursor ▸ (by decide)⟩

private theorem projectionCellRelation {final : Wasm.Store Host} {values : List Wasm.Value}
    (post : ProjectionWasmPost final values) {location : Location} {cell : HeapCell}
    {address : Word32}
    (found : findCell? projectionFinal.heap location = some cell)
    (mapped : (projectionWitness final).locations.lookup? location = some address) :
    CellRel final.host.runtime.heap (projectionWitness final) address cell := by
  obtain ⟨rfl, rfl⟩ := projectionLocation mapped
  cases found
  obtain ⟨_, read, classified, rfl, minimum, aligned, extent⟩ := projectionHeader post
  refine .dead rfl rfl ⟨_, rfl⟩ ⟨⟨_, read, classified, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    minimum, aligned, ?_⟩, ?_⟩
  · simpa only [post.size, post.cursor] using extent
  · omega

private theorem projectionRuntimeRelated {final : Wasm.Store Host} {values : List Wasm.Value}
    (post : ProjectionWasmPost final values) :
    ConcreteRuntimeRel final.host.runtime (projectionWitness final) projectionFinal := by
  refine ⟨?_, ?_, post.world, ?_⟩
  · refine {
      frontier := ⟨?_, ?_, ?_⟩
      frontierBase := ?_
      witnessWellFormed := ?_
      locationsBeforeNext := fun _ _ found => projectionCellIndex found
      releaseFuelBound := ?_
      descriptorsOwned := ?_
      descriptorRegion := ?_
      descriptorDisjoint := ?_
      semanticToConcrete := ?_
      concreteToSemantic := ?_
      promoted := by intro _ _ present; cases present }
    · rw [post.cursor]; decide
    · rw [post.cursor, post.size]
    · intro _ lower upper
      rw [post.cursor] at lower
      rw [post.size] at upper
      omega
    · rw [post.cursor]; decide
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ found
        obtain ⟨_, rfl⟩ := projectionLocation found
        rfl
      · intro _ _ _ l r
        obtain ⟨rfl, _⟩ := projectionLocation l
        obtain ⟨rfl, _⟩ := projectionLocation r
        rfl
      · intro _ _ found; cases found
      · intro _ _ _ found; cases found
      · intro _ _ _ _ _ found; cases found
    · rw [post.cursor]; decide
    · intro _ _ found
      cases projectionDescriptor found
      obtain ⟨_, _, _, _, minimum, _, extent⟩ := projectionHeader post
      omega
    · intro _ _ found
      cases projectionDescriptor found
      obtain ⟨header, read, _, _, minimum, aligned, extent⟩ := projectionHeader post
      exact ⟨header, read, minimum, aligned, extent⟩
    · intro _ _ _ _ leftFound rightFound distinct _ _ _ _
      cases projectionDescriptor leftFound
      cases projectionDescriptor rightFound
      exact (distinct rfl).elim
    · intro location _ found
      have := projectionCellIndex found
      interval_cases location
      exact ⟨_, rfl, projectionCellRelation post found rfl⟩
    · intro _ _ found
      obtain ⟨rfl, rfl⟩ := projectionLocation found
      exact ⟨_, rfl, projectionCellRelation post rfl found⟩
  · rw [post.globals]
    exact ConcreteGlobalsRel.declared _ []
  · rw [post.trace]
    exact ConcreteTraceRel.empty _

private def projectionCheck : Prop :=
  match checkUnifiedCompilation projectionProgram with
  | .error _ => False
  | .ok compiled =>
    let wasm := compiled.target.wasmModule
    let start := projectionStore compiled.symbolic wasm
    (.partialApply projectionCallee 2 1 #[.tobject] .tobject) ∈
        compiled.symbolic.runtimeOperations.toList ∧
      (.closureMatches projectionCallee 2 1) ∈
        compiled.symbolic.runtimeOperations.toList ∧
      match wasm.findExport projectionEntry.toString with
      | none => False
      | some index =>
        match Wasm.run 64 wasm index start [.i32 5] compiled.hosts.env with
        | .Success values final => ProjectionWasmPost final values
        | _ => False

attribute [local cbv_opaque] Wasm.runTail Wasm.execOne Wasm.run Wasm.exec
  Wasm.Mem.empty LinearMemory.withPages
attribute [local cbv_eval] Wasm.run.eq_1 Wasm.exec.eq_1 Wasm.exec.eq_2 Wasm.execOne.eq_def

private theorem projectionSupported : supportedProgram projectionProgram = true := by
  cbv

private theorem projectionSource :
    ExecEvaluates validationExternals (initialState projectionProgram projectionEntry #[nat 2])
      (ReturnedObservation projectionFinal (nat 2)) := by
  apply run_done_sound _ _ 16
  cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 500000 in
private theorem projectionComputes : projectionCheck := by
  cbv
  exact ⟨.head _, .tail _ (.tail _ (.head _)), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Positive executable sibling to `saturatedClosureCandidate_boundary`. When
both callee parameters have ordinary `tobject` ABI, the unfiltered compiler
emits the exact `closureMatches` operation at capture count `1`, and the
generated Wasm export returns the captured word with no host failure while
refining the released closure state. -/
theorem saturatedClosureCandidate_positive :
    supportedProgram projectionProgram = true ∧
    ExecEvaluates validationExternals (initialState projectionProgram projectionEntry #[nat 2])
      (ReturnedObservation projectionFinal (nat 2)) ∧
    ∃ symbolic target hosts,
      lowerSupported projectionProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      (.partialApply projectionCallee 2 1 #[.tobject] .tobject) ∈
        symbolic.runtimeOperations.toList ∧
      (.closureMatches projectionCallee 2 1) ∈ symbolic.runtimeOperations.toList ∧
      let start := projectionStore symbolic target.wasmModule
      ClosureTablesAgree start
        (initialWitness (closureDispatch symbolic) (closureDescriptors symbolic)) ∧
      start.host.failure? = none ∧
      start.host.runtime.heap.AddressSpaceBudget (ClosureLayout.ofCaptures #[.tobject]).allocationBytes ∧
      (∃ index final,
        target.wasmModule.findExport projectionEntry.toString = some index ∧
        Wasm.run 64 target.wasmModule index start [.i32 5] hosts.env = .Success [.i32 5] final ∧
        final.host.failure? = none) ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule projectionEntry.toString
        start [.i32 5] (RefinedReturnPost projectionFinal (nat 2) .tobject []) := by
  refine ⟨projectionSupported, projectionSource, ?_⟩
  have computed := projectionComputes
  unfold projectionCheck at computed
  split at computed
  · contradiction
  · rename_i compiled checked
    obtain ⟨lowered, validated, adapted, resolved⟩ := compilationEquations checked
    obtain ⟨allocates, hasMatcher, runs⟩ := computed
    have budget : MemoryState.AddressSpaceBudget
        (projectionStore compiled.symbolic compiled.target.wasmModule).host.runtime.heap
        (ClosureLayout.ofCaptures #[.tobject]).allocationBytes := by
      constructor
      · change 0 < heapBase
        decide
      · change heapBase + (ClosureLayout.ofCaptures #[.tobject]).allocationBytes ≤ wordModulus
        decide
    refine ⟨_, _, _, lowered, validated, adapted, resolved, allocates, hasMatcher, ⟨rfl, rfl⟩,
      rfl, budget, ?_⟩
    split at runs
    · exact runs.elim
    · rename_i index exported
      split at runs
      · rename_i values final ran
        have succeeded : Wasm.run 64 compiled.target.wasmModule index
            (projectionStore compiled.symbolic compiled.target.wasmModule)
            [.i32 5] compiled.hosts.env = .Success [.i32 5] final := by
          simpa only [runs.returned] using ran
        refine ⟨⟨index, final, exported, succeeded, runs.clear⟩, index, exported, ?_⟩
        refine Wasm.TerminatesWith.of_run 64 values final ran ?_
        exact ⟨projectionWitness final, .i32 5, projectionRuntimeRelated runs, runs.clear,
          .word32 (.tobject (.tagged (.immediate 2 (by decide)))), runs.returned⟩
      · exact runs.elim

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProjectionExample
