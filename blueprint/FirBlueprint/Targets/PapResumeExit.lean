import FirBlueprint.Targets.PapPathCompare
import FirTalos.ConcreteStructuredSimulation

/-!
# Post-body dispatch-frame exit and self-reload for PAP closure dispatch

After a matched PAP closure-dispatch candidate body finishes executing with an
empty residual program `[]`, the structured Wasm machine still carries `n > 0`
enclosing conditional frames recorded by `dispatchFrames locals rest frames n`:
`n - 1` inner empty-continuation labels above one outer label holding `rest`.

This module proves:
1. Exiting all `n` dispatch frames takes exactly `n` transitions of
   `StructuredWasmStep`, restoring `locals.values` onto `done` and exposing
   `rest` over `frames`.
2. When `rest = .localGet ri :: .localSet ri :: k` and `done.get ri = some val`,
   the reload/write pair executes in exactly `2` further transitions and leaves
   `{ done with values := locals.values }` unchanged.
3. Combining both gives an exact `n + 2` step continuation directly to `k`.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem list_set_eq_self_of_getElem?_eq_some
    {α : Type*} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) :
    xs.set i v = xs := by
  induction xs generalizing i with
  | nil =>
      simp at h
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          simp only [List.set_cons_succ, ih h]

/-- If `locals.get ri = some v`, then writing `v` back to slot `ri` succeeds
and leaves `locals` unchanged. -/
theorem locals_set?_eq_self_of_get
    {locals : Wasm.Locals} {ri : Nat} {v : Wasm.Value}
    (hGet : locals.get ri = some v) :
    locals.set? ri v = some locals := by
  cases locals with
  | mk params locs vals =>
      unfold Wasm.Locals.get at hGet
      unfold Wasm.Locals.set?
      by_cases hParam : ri < params.length
      · simp only [hParam, ↓reduceIte] at hGet ⊢
        have hSet : params.set ri v = params :=
          list_set_eq_self_of_getElem?_eq_some hGet
        simp only [hSet]
      · by_cases hLoc : ri - params.length < locs.length
        · have hSum : ri < params.length + locs.length := by omega
          simp only [hParam, hSum, ↓reduceIte] at hGet ⊢
          have hSet : locs.set (ri - params.length) v = locs :=
            list_set_eq_self_of_getElem?_eq_some hGet
          simp only [hSet]
        · have hNotSum : ¬ ri < params.length + locs.length := by omega
          simp only [hParam, hNotSum, ↓reduceIte] at hGet
          cases hGet

/-- Exiting `n > 0` enclosing closure-dispatch frames from an empty body takes
exact `n` structured Wasm transitions, restores `locals.values` as the operand
stack of `done`, and exposes the saved continuation `rest` over `frames`. -/
theorem structuredWasmLeaveDispatchFramesFinitePath
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {after : Wasm.Store Host} {locals done : Wasm.Locals}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    {n : Nat} (hn : 0 < n) :
    FinitePath (StructuredWasmStep m env) n
      ⟨after, .running done [], dispatchFrames locals rest frames n⟩
      ⟨after, .running { done with values := locals.values } rest, frames⟩ := by
  cases n with
  | zero =>
      cases hn
  | succ c =>
      have hFrames :
          dispatchFrames locals rest frames (c + 1) =
            List.replicate c (.label 0 locals.values []) ++
              .label 0 locals.values rest :: frames := by
        simp only [dispatchFrames, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
      rw [hFrames]
      exact structuredWasmLeaveReplicatedClosureLabelsFinitePath
        (module := m) (hostEnv := env) (store := after) (locals := done)
        (belowStack := locals.values) (rest := rest) (frames := frames) c

/-- When `done.get ri = some val`, executing `.localGet ri :: .localSet ri :: k`
with restored stack `locals.values` takes exact `2` structured Wasm transitions
and arrives at `k` with the exact same restored locals
`{ done with values := locals.values }`. -/
theorem structuredWasmReloadRestoredLocalFinitePath
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {after : Wasm.Store Host} {locals done : Wasm.Locals}
    {ri : Nat} {val : Wasm.Value} {k : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (hget : done.get ri = some val) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨after, .running { done with values := locals.values }
        (.localGet ri :: .localSet ri :: k), frames⟩
      ⟨after, .running { done with values := locals.values } k, frames⟩ := by
  have hGetRestored :
      ({ done with values := locals.values } : Wasm.Locals).get ri =
        some val := by
    simpa [Wasm.Locals.get] using hget
  have hSetSelf : done.set? ri val = some done :=
    locals_set?_eq_self_of_get hget
  have hSetStacked :
      ({ done with values := val :: locals.values } : Wasm.Locals).set?
          ri val =
        some { done with values := val :: locals.values } :=
    locals_set?_with_values (val :: locals.values) hSetSelf
  have hLoad :
      StructuredWasmStep m env
        ⟨after, .running { done with values := locals.values }
          (.localGet ri :: .localSet ri :: k), frames⟩
        ⟨after, .running { done with values := val :: locals.values }
          (.localSet ri :: k), frames⟩ := by
    apply StructuredWasmStep.atomic (fuel := 1)
    · trivial
    · simp only [Wasm.execOne.eq_def, hGetRestored]
  have hStore :
      StructuredWasmStep m env
        ⟨after, .running { done with values := val :: locals.values }
          (.localSet ri :: k), frames⟩
        ⟨after, .running { done with values := locals.values } k, frames⟩ := by
    apply StructuredWasmStep.atomic (fuel := 1)
    · trivial
    · simp only [Wasm.execOne.eq_def, hSetStacked]
  exact .cons hLoad (.cons hStore (.refl _))

/-- Combined `n + 2`-step continuation: exiting `n > 0` closure-dispatch frames
into `.localGet ri :: .localSet ri :: k` (when `done.get ri = some val`) and
executing the reload/write pair reaches `k` with exact restored locals
`{ done with values := locals.values }` over `frames`. -/
theorem structuredWasmLeaveDispatchFramesAndReloadFinitePath
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {after : Wasm.Store Host} {locals done : Wasm.Locals}
    {ri : Nat} {val : Wasm.Value} {k : Wasm.Program}
    {frames : List StructuredWasmFrame}
    {n : Nat} (hn : 0 < n)
    (hget : done.get ri = some val) :
    FinitePath (StructuredWasmStep m env) (n + 2)
      ⟨after, .running done [],
        dispatchFrames locals (.localGet ri :: .localSet ri :: k) frames n⟩
      ⟨after, .running { done with values := locals.values } k, frames⟩ :=
  (structuredWasmLeaveDispatchFramesFinitePath hn).trans
    (structuredWasmReloadRestoredLocalFinitePath hget)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
