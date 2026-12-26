import FirTalos.Binary.ExternalEmbeddingStep
import FirTalos.Binary.ExternalEmbeddingLet
import FirTalos.Binary.ExternalEmbeddingRelease
import FirTalos.Binary.ExternalEmbeddingInit

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (FVarId Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

/-- A return from a scope advances in lockstep. -/
theorem ret_step {m : Spec.Module} {src other : ExternalOracle .bits32}
    {ρ : Renaming} {s t : St} {v w : Val} {mode : ResultMode}
    (st : States ρ s t) (values : V ρ v w)
    (left : s.control = .ret v mode) (right : t.control = .ret w mode) :
    Advances m src other s t := by
  cases s with
  | mk sourceControl sourceFrames sourceRt =>
    cases t with
    | mk targetControl targetFrames targetRt =>
      cases left
      cases right
      cases sourceFrames with
      | nil =>
        cases targetFrames with
        | nil =>
          constructor
          · intro next more
            cases obs : observe sourceRt.heap v with
            | error err => cases err <;> simp [step, advance, obs] at more
            | ok result => simp [step, advance, obs] at more
          · intro guard trace bad
            cases guard
        | cons targetFrame targetTail => cases st.frames
      | cons sourceFrame sourceTail =>
        cases targetFrames with
        | nil => cases st.frames
        | cons targetFrame targetTail =>
          cases st.frames with
          | cons frameRel tailRel =>
            cases frameRel with
            | @bind sourceScope targetScope x ty body scopes =>
              have parent : States ρ
                  { control := .ret v mode, frames := sourceTail, rt := sourceRt }
                  { control := .ret w mode, frames := targetTail, rt := targetRt } :=
                ⟨st.control, tailRel, st.rt⟩
              have relatedStates := continueLet_both (x := x) (ty := ty) (body := body)
                parent scopes values
              have related := relatedStates.next
              apply related.advance
              · cases op : Spec.continueLet
                    (st := ({ control := .ret v mode, frames := sourceTail, rt := sourceRt } : St))
                    (s := sourceScope) (x := x) (t := ty) (k := body) (v := v) with
                | error err => cases err <;> simp [step, advance, op, Continue,
                    Bind.bind, Except.bind]
                | ok next => simp [step, advance, op, Continue, Bind.bind,
                    Except.bind, pure, Pure.pure, Except.pure]
              · cases op : Spec.continueLet
                    (st := ({ control := .ret w mode, frames := targetTail, rt := targetRt } : St))
                    (s := targetScope) (x := x) (t := ty) (k := body) (v := w) with
                | error err => cases err <;> simp [step, advance, op, Continue,
                    Bind.bind, Except.bind]
                | ok next => simp [step, advance, op, Continue, Bind.bind,
                    Except.bind, pure, Pure.pure, Except.pure]
            | @apply xs ys args =>
              have related : Next
                  { control := .apply v xs, frames := sourceTail, rt := sourceRt }
                  { control := .apply w ys, frames := targetTail, rt := targetRt } := by
                exact ⟨ρ, ⟨.apply values args, tailRel, st.rt⟩⟩
              have both : Both Next
                  (.ok { control := .apply v xs, frames := sourceTail, rt := sourceRt })
                  (.ok { control := .apply w ys, frames := targetTail, rt := targetRt }) := .ok related
              apply both.advance
              · simp [step, advance, Continue, pure, Except.pure]
              · simp [step, advance, Continue, pure, Except.pure]
            | ground =>
              constructor
              · intro next more
                cases run : Spec.persistAt sourceRt.heap.size sourceRt.heap v with
                | error err => cases err <;> simp [step, advance, run, Bind.bind,
                    Except.bind] at more
                | ok heapLeft =>
                    simp [step, advance, run] at more
                    cases more
                    obtain ⟨heapRight, runRight, heaps'⟩ :=
                      persistAt_more sourceRt.heap.size targetRt.heap.size sourceRt.heap targetRt.heap
                        v w heapLeft st.rt.heap.size st.rt.heap values run
                    let rightRuntime := { targetRt with heap := heapRight }
                    refine ⟨{ control := .ret w mode, frames := targetTail, rt := rightRuntime }, ?_, ?_⟩
                    · simp [step, advance, runRight, rightRuntime, Bind.bind, Except.bind,
                        Pure.pure, Except.pure]
                    · exact ⟨ρ, ⟨st.control, tailRel,
                        ⟨heaps', st.rt.globals, st.rt.world, st.rt.trace⟩⟩⟩
              · intro guard trace bad
                cases guard
            | cache name =>
              constructor
              · intro next more
                cases run : Spec.cache sourceRt name v with
                | error err => cases err <;> simp [step, advance, run, Bind.bind,
                    Except.bind] at more
                | ok rtLeft =>
                    simp [step, advance, run] at more
                    cases more
                    obtain ⟨rtRight, runRight, runtimes'⟩ := cache_more st.rt values run
                    refine ⟨{ control := .ret w mode, frames := targetTail, rt := rtRight }, ?_, ?_⟩
                    · simp [step, advance, runRight, Bind.bind, Except.bind,
                        Pure.pure, Except.pure]
                    · exact ⟨ρ, ⟨st.control, tailRel, runtimes'⟩⟩
              · intro guard trace bad
                cases guard
            | @init xs ys name kind rest entry args =>
              constructor
              · intro next more
                cases run : Spec.finishInit m sourceRt name kind v with
                | error err => cases err <;> simp [step, advance, run, Bind.bind,
                    Except.bind] at more
                | ok rtLeft =>
                    simp [step, advance, run] at more
                    cases more
                    obtain ⟨rtRight, runRight, runtimes'⟩ := finishInit_more st.rt values run
                    refine ⟨⟨.initialize rest entry ys, targetTail, rtRight⟩, ?_, ?_⟩
                    · simp [step, advance, runRight, Bind.bind, Except.bind,
                        Pure.pure, Except.pure]
                    · exact ⟨ρ, ⟨.initialize rest entry args, tailRel, runtimes'⟩⟩
              · intro guard trace bad
                cases guard

end FirTalos.Binary.ExternalEmbedding
