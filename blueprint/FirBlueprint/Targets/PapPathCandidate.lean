import FirTalos.ConcreteClosureDispatch

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- For an executable closure candidate at a related live closure heap cell, a
nonzero matcher result is equivalent to matching the closure's exact source
matcher instruction pair `(function, arity, fixed)`. -/
theorem closureCandidate_matched_ne_zero_iff_sourceMatcher
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {fn : Name}
    {arity : Nat}
    {caps : Array Value}
    (c : ClosureCandidateCase sm sf labels m spec initial cid idx address)
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure fn arity caps) :
    c.matched ≠ 0 ↔
      c.source.1 = [.localGet cid, .call (.runtime (.closureMatches fn arity caps.size))] := by
  have hMatched :=
    c.matched_eq_of_refines runtimeRelated dispatchEq descriptorsEq mapped
      cellFound cellLive cellObjectEq
  constructor
  · intro hNe
    have hId :
        (fn == c.function && arity == c.arity && caps.size == c.fixed) = true := by
      cases hCond : (fn == c.function && arity == c.arity && caps.size == c.fixed) with
      | false =>
          rw [hCond] at hMatched
          simp only [Bool.false_eq_true, ↓reduceIte] at hMatched
          exact False.elim (hNe hMatched)
      | true => rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hId
    rcases hId with ⟨⟨hFn, hArity⟩, hFixed⟩
    rw [c.sourceMatcher, hFn, hArity, hFixed]
  · intro hSrc
    have hEq := c.sourceMatcher.symm.trans hSrc
    injection hEq with _ hRest
    injection hRest with hCall _
    injection hCall with hTarget
    injection hTarget with hOp
    injection hOp with hFn hArity hFixed
    have hCond :
        (fn == c.function && arity == c.arity && caps.size == c.fixed) = true := by
      simp only [hFn, hArity, hFixed, beq_self_eq_true, Bool.and_self]
    rw [hCond] at hMatched
    simp only [↓reduceIte] at hMatched
    rw [hMatched]
    decide

/-- On any executable closure-candidate list whose compiled sources equal the
candidates emitted for a declaration list `decls`, the existence of a nonzero
matcher is equivalent to the existence of a declaration in `decls` emitting a
branch with the live closure's exact `(fn, arity, caps.size)` matcher. -/
theorem exists_closureCandidate_matched_ne_zero_iff_of_decls
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {fn : Name}
    {arity : Nat}
    {caps : Array Value}
    {p : Fir.LeanIR.ImpureProgram}
    {declId : FVarId}
    {resultKind : AbiKind}
    {argumentCode : List Instruction}
    {argumentKinds : Array AbiKind}
    {decls : List (LCNF.Decl .impure)}
    (cs : List (ClosureCandidateCase sm sf labels m spec initial cid idx address))
    (sourcesEq :
      cs.map (·.source) =
        decls.flatMap
          (compileClosureCandidatesForTarget p declId cid resultKind argumentCode argumentKinds))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure fn arity caps) :
    (∃ c ∈ cs, c.matched ≠ 0) ↔
      ∃ target ∈ decls, ∃ branch,
        ([.localGet cid, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
          compileClosureCandidatesForTarget p declId cid resultKind argumentCode argumentKinds
            target := by
  constructor
  · rintro ⟨c, hcMem, hcMatched⟩
    have hcMatcher :=
      (closureCandidate_matched_ne_zero_iff_sourceMatcher c runtimeRelated dispatchEq
        descriptorsEq mapped cellFound cellLive cellObjectEq).mp hcMatched
    have hSourceMem :
        c.source ∈
          decls.flatMap
            (compileClosureCandidatesForTarget p declId cid resultKind argumentCode
              argumentKinds) := by
      rw [← sourcesEq]
      exact List.mem_map.mpr ⟨c, hcMem, rfl⟩
    obtain ⟨target, hTargetMem, hRowMem⟩ := List.mem_flatMap.mp hSourceMem
    refine ⟨target, hTargetMem, c.source.2, ?_⟩
    rw [← hcMatcher]
    exact hRowMem
  · rintro ⟨target, hTargetMem, branch, hRowMem⟩
    have hFlatMem :
        ([.localGet cid, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
          cs.map (·.source) := by
      rw [sourcesEq]
      exact List.mem_flatMap.mpr ⟨target, hTargetMem, hRowMem⟩
    obtain ⟨c, hcMem, hcSource⟩ := List.mem_map.mp hFlatMem
    refine ⟨c, hcMem, ?_⟩
    exact
      (closureCandidate_matched_ne_zero_iff_sourceMatcher c runtimeRelated dispatchEq
        descriptorsEq mapped cellFound cellLive cellObjectEq).mpr
        (congrArg Prod.fst hcSource)

/-- Specialization of `exists_closureCandidate_matched_ne_zero_iff_of_decls` to
all declarations of a program `p`. -/
theorem exists_closureCandidate_matched_ne_zero_iff
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {fn : Name}
    {arity : Nat}
    {caps : Array Value}
    {p : Fir.LeanIR.ImpureProgram}
    {declId : FVarId}
    {resultKind : AbiKind}
    {argumentCode : List Instruction}
    {argumentKinds : Array AbiKind}
    (cs : List (ClosureCandidateCase sm sf labels m spec initial cid idx address))
    (sourcesEq :
      cs.map (·.source) =
        p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId cid resultKind argumentCode argumentKinds))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure fn arity caps) :
    (∃ c ∈ cs, c.matched ≠ 0) ↔
      ∃ target ∈ p.decls, ∃ branch,
        ([.localGet cid, .call (.runtime (.closureMatches fn arity caps.size))], branch) ∈
          compileClosureCandidatesForTarget p declId cid resultKind argumentCode argumentKinds
            target := by
  refine
    (exists_closureCandidate_matched_ne_zero_iff_of_decls cs sourcesEq runtimeRelated
      dispatchEq descriptorsEq mapped cellFound cellLive cellObjectEq).trans ?_
  constructor
  · rintro ⟨target, hMem, branch, hBranch⟩
    exact ⟨target, Array.mem_toList_iff.mp hMem, branch, hBranch⟩
  · rintro ⟨target, hMem, branch, hBranch⟩
    exact ⟨target, Array.mem_toList_iff.mpr hMem, branch, hBranch⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
