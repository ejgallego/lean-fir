import FirTalos.ConcreteClosureDispatch

/-! Filtering concrete `ClosureCandidateCase` lists along a name-filtered
closure-dispatch candidate row list, and adapting the filtered
`compileClosureDispatch` instruction sequence via `instructions_compileClosureDispatch`. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Filtering a mapped list by a predicate `q` commutes with `List.map`
whenever `q (f x) = p x` on every element of the list. -/
private theorem list_filter_map_eq_map_filter
    {α : Type _} {β : Type _}
    (f : α → β) (p : α → Bool) (q : β → Bool)
    (xs : List α) (hAgree : ∀ x ∈ xs, q (f x) = p x) :
    (xs.map f).filter q = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : q (f x) = p x := hAgree x List.mem_cons_self
      have hTail : ∀ y ∈ xs, q (f y) = p y := fun y hy =>
        hAgree y (List.mem_cons_of_mem x hy)
      cases hp : p x with
      | false =>
          have hq : q (f x) = false := hx.trans hp
          simp only [List.map_cons, List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte]
          exact ih hTail
      | true =>
          have hq : q (f x) = true := hx.trans hp
          simp only [List.map_cons, List.filter_cons, hq, hp, ↓reduceIte]
          exact congrArg (f x :: ·) (ih hTail)

/-- Any row-level filter `keep` that inspects `.closureMatches` guards by
`names.contains` transports a complete `ClosureCandidateCase` enumeration of
`p.decls` to the exact name-filtered candidate case list. -/
theorem filteredClosureCandidateRows_eq_filteredCases_map_source
    {p : ImpureProgram} {names : Array Name}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {m : Wasm.Module} {spec : Wasm.HostSpec Host} {st : Wasm.Store Host}
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    {closureIndex : Nat} {addr : Word32}
    (cs : List (ClosureCandidateCase sm sf labels m spec st closureId closureIndex addr))
    (hAll :
      p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds) =
        cs.map (·.source))
    {keep : (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction) → Bool}
    (hKeepRow : ∀ (fn : Name) (arity fixed : Nat) (branch : List Fir.Wasm.Instruction),
      keep ([.localGet closureId, .call (.runtime (.closureMatches fn arity fixed))], branch) =
        names.contains fn)
    (hFilter :
      (p.decls.filter fun d => names.contains d.name).toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds) =
        (p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds)).filter keep) :
    (p.decls.filter fun d => names.contains d.name).toList.flatMap
        (compileClosureCandidatesForTarget p declId closureId resultKind
          argumentCode argumentKinds) =
      (cs.filter fun c => names.contains c.function).map (·.source) := by
  rw [hFilter, hAll]
  apply list_filter_map_eq_map_filter (·.source) (fun c => names.contains c.function) keep cs
  intro c _
  cases hSrc : c.source with
  | mk matcher branch =>
      have hMatcher :
          matcher =
            [.localGet closureId,
              .call (.runtime (.closureMatches c.function c.arity c.fixed))] := by
        have h := c.sourceMatcher
        rw [hSrc] at h
        exact h
      rw [hMatcher]
      exact hKeepRow c.function c.arity c.fixed branch

/-- Talos adaptation of `compileClosureDispatch` under a name-filtered
`closureCandidates?` slice produces the exact `resolvedClosureCandidateChain`
of the correspondingly name-filtered `ClosureCandidateCase` list followed by the
result-local reload. -/
theorem instructions_compileClosureDispatch_filteredCases
    {ctx : Fir.Wasm.Context} {p : ImpureProgram} {names : Array Name}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {m : Wasm.Module} {spec : Wasm.HostSpec Host} {st : Wasm.Store Host}
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    {closureIndex resultIndex : Nat} {addr : Word32}
    (cs : List (ClosureCandidateCase sm sf labels m spec st closureId closureIndex addr))
    (hProg : ctx.program = p)
    (hAll :
      p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds) =
        cs.map (·.source))
    {keep : (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction) → Bool}
    (hKeepRow : ∀ (fn : Name) (arity fixed : Nat) (branch : List Fir.Wasm.Instruction),
      keep ([.localGet closureId, .call (.runtime (.closureMatches fn arity fixed))], branch) =
        names.contains fn)
    (hFilter :
      (p.decls.filter fun d => names.contains d.name).toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds) =
        (p.decls.toList.flatMap
          (compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds)).filter keep)
    (closureFound :
      findFVar? (functionBindings sf) closureId = some closureIndex)
    (resultFound :
      findFVar? (functionBindings sf) declId = some resultIndex) :
    FirTalos.instructions sm sf labels
        (compileClosureDispatch
          { ctx with closureCandidates? := some (p.decls.filter fun d => names.contains d.name) }
          declId closureId resultKind argumentCode argumentKinds) =
      .ok (resolvedClosureCandidateChain (cs.filter fun c => names.contains c.function) ++
        [.localGet resultIndex]) := by
  have hFiltered :=
    filteredClosureCandidateRows_eq_filteredCases_map_source cs hAll hKeepRow hFilter
  apply instructions_compileClosureDispatch
    (context := { ctx with
      closureCandidates? := some (p.decls.filter fun d => names.contains d.name) })
    (cs.filter fun c => names.contains c.function)
  · simpa [hProg] using hFiltered
  · exact closureFound
  · exact resultFound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
