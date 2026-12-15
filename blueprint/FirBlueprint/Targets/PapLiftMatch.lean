import Fir.Wasm.Concrete.ClosureRuntime
import FirTalos.ConcreteRuntime

open Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Preserving `readClosureMetadata` across a dispatch-table replacement
preserves every successful `closureMatches` query. -/
theorem closureMatches_redispatch
    {state : MemoryState} {dispatch d : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {object : Word32}
    {function : Lean.Name} {arity fixed : Nat} {matched : UInt32}
    (hMeta : ∀ addr metadata,
      readClosureMetadata state dispatch descriptors addr = .ok metadata →
      readClosureMetadata state d descriptors addr = .ok metadata)
    (hMatch : closureMatches state dispatch descriptors object function arity fixed =
      .ok matched) :
    closureMatches state d descriptors object function arity fixed = .ok matched := by
  unfold closureMatches at hMatch ⊢
  cases hRead : readClosureMetadata state dispatch descriptors object with
  | error err =>
      simp only [hRead, Bind.bind, Except.bind] at hMatch
      cases hMatch
  | ok metadata =>
      have hRead' := hMeta object metadata hRead
      simpa only [hRead, hRead', Bind.bind, Except.bind] using hMatch

/-- Preserving `readClosureMetadata` across a dispatch-table replacement
preserves every successful `takeClosureApplication`, covering persistent,
shared (live), and exclusive (released) closures uniformly. -/
theorem takeClosureApplication_redispatch
    {state nextHeap : MemoryState} {dispatch d : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {object : Word32}
    {application : ClosureApplication}
    (hMeta : ∀ addr metadata,
      readClosureMetadata state dispatch descriptors addr = .ok metadata →
      readClosureMetadata state d descriptors addr = .ok metadata)
    (hTake : takeClosureApplication state dispatch descriptors object =
      .ok (nextHeap, application)) :
    takeClosureApplication state d descriptors object =
      .ok (nextHeap, application) := by
  unfold takeClosureApplication at hTake ⊢
  cases hRead : readClosureMetadata state dispatch descriptors object with
  | error err =>
      simp only [hRead, Bind.bind, Except.bind] at hTake
      cases hTake
  | ok metadata =>
      have hRead' := hMeta object metadata hRead
      simpa only [hRead, hRead', Bind.bind, Except.bind] using hTake

/-- Invert a successful `closureMatchesStep` host return into its singleton
`.i32` argument and result, underlying `closureMatches` result, and either a
non-consuming miss or a consuming `takeClosureApplication` hit. -/
theorem closureMatchesStep_return_inv
    {name : Lean.Name} {arity fixed : Nat}
    {st next : Wasm.Store Host} {args res : List Wasm.Value}
    (hStep : closureMatchesStep name arity fixed st args = .Return res next) :
    ∃ bits matched,
      args = [.i32 bits] ∧
      res = [.i32 matched] ∧
      closureMatches st.host.runtime.heap st.host.closureDispatch
        st.host.closureDescriptors (Word32.ofUInt32 bits) name arity fixed =
        .ok matched ∧
      ((matched == 0) = true ∧ next = clearFailure st ∨
        (matched == 0) = false ∧
        ∃ heap application,
          takeClosureApplication st.host.runtime.heap st.host.closureDispatch
            st.host.closureDescriptors (Word32.ofUInt32 bits) =
            .ok (heap, application) ∧
          next = { replaceHeap st heap with host := {
            (replaceHeap st heap).host with
              closureApplication? := some application } }) := by
  unfold closureMatchesStep at hStep
  cases args with
  | nil =>
      simp only [trap] at hStep
      cases hStep
  | cons v rest =>
      cases rest with
      | cons v2 rest2 =>
          simp only [trap] at hStep
          cases hStep
      | nil =>
          cases v with
          | i64 _ | f32 _ | f64 _ | v128 _ | funcref _ | externref _ | exnref _ | anyref _ =>
              simp only [trap] at hStep
              cases hStep
          | i32 bits =>
              simp only at hStep
              have hHeapEq : (clearFailure st).host.runtime.heap = st.host.runtime.heap := rfl
              have hDispEq : (clearFailure st).host.closureDispatch = st.host.closureDispatch := rfl
              have hDescEq :
                  (clearFailure st).host.closureDescriptors = st.host.closureDescriptors := rfl
              rw [hHeapEq, hDispEq, hDescEq] at hStep
              cases hMatch : closureMatches st.host.runtime.heap st.host.closureDispatch
                  st.host.closureDescriptors (Word32.ofUInt32 bits) name arity fixed with
              | error err =>
                  simp only [hMatch, trap] at hStep
                  cases hStep
              | ok matched =>
                  simp only [hMatch] at hStep
                  cases hZero : (matched == 0) with
                  | true =>
                      simp only [hZero, ↓reduceIte, Wasm.HostResult.Return.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl⟩
                      exact ⟨bits, matched, rfl, rfl, hMatch, .inl ⟨hZero, rfl⟩⟩
                  | false =>
                      simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hStep
                      cases hTake : takeClosureApplication st.host.runtime.heap
                          st.host.closureDispatch st.host.closureDescriptors
                          (Word32.ofUInt32 bits) with
                      | error err =>
                          simp only [hTake, trap] at hStep
                          cases hStep
                      | ok resApp =>
                          rcases resApp with ⟨heap, application⟩
                          simp only [hTake, Wasm.HostResult.Return.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl⟩
                          exact ⟨bits, matched, rfl, rfl, hMatch,
                            .inr ⟨hZero, heap, application, hTake, rfl⟩⟩

/-- Any successful `closureMatchesStep` return is preserved when replacing
`st.host.closureDispatch` with any `d : ClosureDispatchTable` that preserves
successful `readClosureMetadata` reads on the current heap. -/
theorem closureMatchesStep_redispatch
    {name : Lean.Name} {arity fixed : Nat}
    {st next : Wasm.Store Host} {args res : List Wasm.Value}
    {d : ClosureDispatchTable} {funcs : List Nat}
    (hMeta : ∀ addr metadata,
      readClosureMetadata st.host.runtime.heap st.host.closureDispatch
        st.host.closureDescriptors addr = .ok metadata →
      readClosureMetadata st.host.runtime.heap d
        st.host.closureDescriptors addr = .ok metadata)
    (hStep : closureMatchesStep name arity fixed st args = .Return res next) :
    closureMatchesStep name arity fixed
        { st with functionIds := funcs, host := { st.host with closureDispatch := d } } args =
      .Return res { next with functionIds := funcs, host := { next.host with closureDispatch := d } } := by
  obtain ⟨bits, matched, rfl, rfl, hMatch, hBranch⟩ :=
    closureMatchesStep_return_inv hStep
  have hMatch' := closureMatches_redispatch hMeta hMatch
  unfold closureMatchesStep
  simp only [clearFailure, replaceHeap]
  rw [hMatch']
  rcases hBranch with ⟨hZero, rfl⟩ | ⟨hZero, heap, application, hTake, rfl⟩
  · simp only [hZero, ↓reduceIte, clearFailure]
  · have hTake' := takeClosureApplication_redispatch hMeta hTake
    simp only [hZero, Bool.false_eq_true, ↓reduceIte, hTake', clearFailure, replaceHeap]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
