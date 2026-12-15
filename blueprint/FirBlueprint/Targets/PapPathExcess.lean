import FirBlueprint.Targets.PapScanChain
import FirTalos.ConcreteClosureDispatch

/-! Exact bounds and overapplication non-matching results for compiler-emitted
closure-dispatch candidate chains.

Every matcher row emitted by `compileClosureCandidatesForTarget` enforces
`fixed < arity`, `fixed + argumentKinds.size ≤ arity`, and nonempty
`argumentKinds`, for arbitrary `ImpureProgram` and arbitrary declaration slices
(without `NamesUnique`). Consequently, when an application overapplies a live
mapped closure (`arity < caps.size + argumentKinds.size`), no candidate row can
carry its matcher guard, and every executable `ClosureCandidateCase` in the
compiled dispatch chain evaluates to `matched = 0`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Any candidate row emitted by `compileClosureCandidatesForTarget` across an
arbitrary list of target declarations satisfies the exact arity, capture-count,
and non-emptiness bounds encoded in its `.closureMatches` guard. -/
theorem closureCandidateRow_bounds_of_mem_list
    {p : ImpureProgram}
    {targets : List (LCNF.Decl .impure)}
    {declId cid : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    {fn : Name} {arity fixed : Nat} {branch : List Fir.Wasm.Instruction}
    (hMem :
      ([.localGet cid, .call (.runtime (.closureMatches fn arity fixed))], branch) ∈
        targets.flatMap
          (compileClosureCandidatesForTarget p declId cid resultKind
            argumentCode argumentKinds)) :
    fixed < arity ∧ fixed + argumentKinds.size ≤ arity ∧ argumentKinds.isEmpty = false := by
  obtain ⟨target, _, hRowMem⟩ := List.mem_flatMap.mp hMem
  obtain ⟨_, _, _, hNonempty, _, _, _⟩ :=
    (mem_compileClosureCandidatesForTarget_iff p declId cid resultKind
      argumentCode argumentKinds target _).mp hRowMem
  obtain ⟨paramKinds, fixed', _, hLt, hLe, hMatcher⟩ :=
    closureCandidateRow_matcher_of_mem_target hRowMem
  have hMatcherEq :
      ([Fir.Wasm.Instruction.localGet cid,
          .call (.runtime (.closureMatches target.name paramKinds.size fixed'))] :
          List Fir.Wasm.Instruction) =
        [.localGet cid, .call (.runtime (.closureMatches fn arity fixed))] :=
    hMatcher.symm
  injection hMatcherEq with _ hTail
  injection hTail with hCall _
  injection hCall with hTarget
  injection hTarget with hOp
  injection hOp with _ hArityEq hFixedEq
  rw [← hArityEq, ← hFixedEq]
  exact ⟨hLt, hLe, hNonempty⟩

/-- Under overapplication (`arity < fixed + argumentKinds.size`), the flattened
candidate rows over an arbitrary target list cannot contain any row guarded by
`.closureMatches fn arity fixed`, regardless of `fn` or `branch`. -/
theorem closureCandidateRow_not_mem_of_overapplication_list
    {p : ImpureProgram}
    {targets : List (LCNF.Decl .impure)}
    {declId cid : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    {fn : Name} {arity fixed : Nat} {branch : List Fir.Wasm.Instruction}
    (hExcess : arity < fixed + argumentKinds.size) :
    ([.localGet cid, .call (.runtime (.closureMatches fn arity fixed))], branch) ∉
      targets.flatMap
        (compileClosureCandidatesForTarget p declId cid resultKind
          argumentCode argumentKinds) := by
  intro hMem
  obtain ⟨_, hLe, _⟩ := closureCandidateRow_bounds_of_mem_list hMem
  omega

/-- When a source call overapplies a live mapped closure
(`arity < caps.size + argumentKinds.size`), every executable candidate case
drawn from `targets.flatMap (compileClosureCandidatesForTarget ...)` fails to
match (`c.matched = 0`), with no `NamesUnique` assumption. -/
theorem closureCandidates_all_unmatched_of_overapplication_list
    {p : ImpureProgram}
    {targets : List (LCNF.Decl .impure)}
    {declId cid : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureIndex : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {fn : Name}
    {arity : Nat}
    {caps : Array Value}
    {cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial cid closureIndex address)}
    (hExcess : arity < caps.size + argumentKinds.size)
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure fn arity caps)
    (hSources :
      cs.map (·.source) =
        targets.flatMap
          (compileClosureCandidatesForTarget p declId cid resultKind
            argumentCode argumentKinds)) :
    ∀ c ∈ cs, c.matched = (0 : UInt32) := by
  intro c hc
  have hMemRow :
      ([.localGet cid, .call (.runtime (.closureMatches c.function c.arity c.fixed))],
          c.source.2) ∈
        targets.flatMap
          (compileClosureCandidatesForTarget p declId cid resultKind
            argumentCode argumentKinds) := by
    have hMemMap : c.source ∈ cs.map (·.source) := List.mem_map_of_mem hc
    rw [hSources] at hMemMap
    simpa [← c.sourceMatcher] using hMemMap
  obtain ⟨_, hBound, _⟩ := closureCandidateRow_bounds_of_mem_list hMemRow
  have hMatchFalse :
      (fn == c.function && arity == c.arity && caps.size == c.fixed) = false := by
    cases hCond : (fn == c.function && arity == c.arity && caps.size == c.fixed) with
    | false => rfl
    | true =>
        exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨_, hArityEq⟩, hFixedEq⟩
        omega
  have hMatched :=
    c.matched_eq_of_refines runtimeRelated dispatchEq descriptorsEq
      mapped cellFound cellLive cellObjectEq
  simp only [hMatchFalse, Bool.false_eq_true, ↓reduceIte] at hMatched
  exact hMatched

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
