import FirBlueprint.Targets.PapPathSelection
import FirBlueprint.Targets.DispatchFirstHit
import FirBlueprint.Targets.DispatchConsumed

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem find?_eq_some_of_split_zero_one
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {cs before suffix : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)}
    {chosen :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address}
    (splitEq : cs = before ++ chosen :: suffix)
    (beforeZero : ∀ b ∈ before, b.matched = (0 : UInt32))
    (chosenMatched : chosen.matched = (1 : UInt32)) :
    cs.find? (fun c => c.matched != 0) = some chosen := by
  have failed : before.find? (fun c => c.matched != 0) = none := by
    apply List.find?_eq_none.mpr
    intro b hb
    simp [beforeZero b hb]
  rw [splitEq, List.find?_append, failed]
  simp [chosenMatched]

/-- Any candidate selected by `find? (fun c => c.matched != 0)` against a live
resolved saturated closure call is a member of the candidate list with guard
value `1`, exact metadata identity with `r`, and a nonmatching prefix split. -/
theorem papResume_selected_properties_of_find?
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {witness : RefinementWitness}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    (cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? r.location = some address)
    {c :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address}
    (selectedFound : cs.find? (fun c => c.matched != 0) = some c) :
    c ∈ cs ∧
      c.matched = (1 : UInt32) ∧
      c.function = r.function ∧
      c.arity = r.arity ∧
      c.fixed = r.captures.size ∧
      (r.function == c.function &&
        r.arity == c.arity &&
        r.captures.size == c.fixed) = true ∧
      ∃ before suffix,
        cs = before ++ c :: suffix ∧
        ∀ b ∈ before, b.matched = (0 : UInt32) := by
  have keptSingle : (#[r.function]).contains r.function = true := by
    simp
  rcases closureCandidates_filter_selection_of_refines cs runtimeRelated dispatchEq
      descriptorsEq mapped r.cellFound r.cellLive r.cellObjectEq keptSingle with
    ⟨hAllZero, _⟩ |
    ⟨before, chosen, suffix, hSplit, hBeforeZero, hMatched, hFn, hArity, hFixed, _, _⟩
  · have hNone : cs.find? (fun c => c.matched != 0) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simp [hAllZero x hx]
    rw [hNone] at selectedFound
    cases selectedFound
  · have hFindChosen : cs.find? (fun c => c.matched != 0) = some chosen :=
      find?_eq_some_of_split_zero_one hSplit hBeforeZero hMatched
    have hEq : chosen = c := Option.some.inj (hFindChosen.symm.trans selectedFound)
    subst hEq
    refine ⟨by rw [hSplit]; simp, hMatched, hFn, hArity, hFixed, ?_, before, suffix,
      hSplit, hBeforeZero⟩
    simp [hFn, hArity, hFixed]

/-- For a resolved saturated closure call and its compiler-generated candidate
list, `find? (fun c => c.matched != 0)` selects a canonical member with guard
value `1`, exact metadata identity with `r`, and a nonmatching prefix split. -/
private theorem papResume_selected_exists
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {witness : RefinementWitness}
    {closureIndex : Nat}
    {address : Word32}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    (cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial site.closureId closureIndex address))
    (candidatesEq :
      (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun target =>
        Fir.Wasm.compileClosureCandidatesForTarget context.program decl.fvarId
          site.closureId site.resultKind site.argumentCode site.argumentKinds target) =
        cs.map (·.source))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? r.location = some address) :
    ∃ c,
      cs.find? (fun c => c.matched != 0) = some c ∧
      c ∈ cs ∧
      c.matched = (1 : UInt32) ∧
      c.function = r.function ∧
      c.arity = r.arity ∧
      c.fixed = r.captures.size ∧
      (r.function == c.function &&
        r.arity == c.arity &&
        r.captures.size == c.fixed) = true ∧
      ∃ before suffix,
        cs = before ++ c :: suffix ∧
        ∀ b ∈ before, b.matched = (0 : UInt32) := by
  obtain ⟨before, selected, suffix, hSplit, hBeforeZero, hMatched, hIdentity⟩ :=
    saturated_first_match site r cs candidatesEq runtimeRelated dispatchEq descriptorsEq mapped
  have hFind : cs.find? (fun c => c.matched != 0) = some selected :=
    find?_eq_some_of_split_zero_one hSplit hBeforeZero hMatched
  have hMeta := hIdentity
  simp only [Bool.and_eq_true, beq_iff_eq] at hMeta
  obtain ⟨⟨hFn, hArity⟩, hFixed⟩ := hMeta
  exact ⟨selected, hFind, by rw [hSplit]; simp, hMatched, hFn.symm, hArity.symm, hFixed.symm,
    hIdentity, before, suffix, hSplit, hBeforeZero⟩

/-- Filtering `cs` by any target-name array containing `r.function` preserves
the exact same first match `c`. -/
private theorem papResume_selected_filtered_find?_eq
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {witness : RefinementWitness}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {names : Array Name}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    (cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? r.location = some address)
    (kept : names.contains r.function = true)
    {c :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address}
    (selectedFound : cs.find? (fun c => c.matched != 0) = some c) :
    (cs.filter (fun c => names.contains c.function)).find? (fun c => c.matched != 0) = some c := by
  rw [← closureCandidates_find?_filter_eq_of_refines cs runtimeRelated dispatchEq
    descriptorsEq mapped r.cellFound r.cellLive r.cellObjectEq kept]
  exact selectedFound

/-- Combined existence and filter-preservation theorem: when `names` retains
`r.function`, both `cs` and `cs.filter (fun c => names.contains c.function)`
select the exact same first match `c`, carrying all metadata and split facts
needed to resume via `saturated_hit_state`. -/
theorem papResume_selected_exists_filtered
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {witness : RefinementWitness}
    {closureIndex : Nat}
    {address : Word32}
    {names : Array Name}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    (cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial site.closureId closureIndex address))
    (candidatesEq :
      (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun target =>
        Fir.Wasm.compileClosureCandidatesForTarget context.program decl.fvarId
          site.closureId site.resultKind site.argumentCode site.argumentKinds target) =
        cs.map (·.source))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? r.location = some address)
    (kept : names.contains r.function = true) :
    ∃ c,
      cs.find? (fun c => c.matched != 0) = some c ∧
      (cs.filter (fun c => names.contains c.function)).find? (fun c => c.matched != 0) = some c ∧
      c ∈ cs ∧
      c.matched = (1 : UInt32) ∧
      c.function = r.function ∧
      c.arity = r.arity ∧
      c.fixed = r.captures.size ∧
      (r.function == c.function &&
        r.arity == c.arity &&
        r.captures.size == c.fixed) = true ∧
      ∃ before suffix,
        cs = before ++ c :: suffix ∧
        ∀ b ∈ before, b.matched = (0 : UInt32) := by
  obtain ⟨c, hFind, hMem, hMatched, hFn, hArity, hFixed, hIdentity, hSplit⟩ :=
    papResume_selected_exists site r cs candidatesEq runtimeRelated dispatchEq descriptorsEq mapped
  have hFilterFind :=
    papResume_selected_filtered_find?_eq r cs runtimeRelated dispatchEq descriptorsEq mapped
      kept hFind
  exact ⟨c, hFind, hFilterFind, hMem, hMatched, hFn, hArity, hFixed, hIdentity, hSplit⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
