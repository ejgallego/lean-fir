import FirBlueprint.Targets.PapResumeExit
import Interpreter.Wasm.Semantics.Lemmas

/-!
# Fuel-indexed Talos `Wasm.exec` continuation lemmas for PAP calls and local reloads

This module provides fuel-explicit Talos `Wasm.exec` lemmas used to connect
PAP closure-dispatch bodies to their call-and-store and post-dispatch reload
continuations:

1. Calling `ix` with `args.reverse ++ locals.values` on the operand stack and
   storing the returned value `v` into local `ri` falls through to
   `(final, updated)` and preserves `updated.values = locals.values`.
2. Propagating `.OutOfFuel` from `Wasm.run f m ix ...` to
   `Wasm.exec (f + 1) m ... [.call ix, .localSet ri]`.
3. Sequencing `Wasm.exec` over appended programs (`exec_append`) and eliminating
   the post-dispatch self-reload `[.localGet ri, .localSet ri]` before an
   arbitrary continuation `rest` whenever `updated.get ri = some v`.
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

/-- Checked local updates (`Wasm.Locals.set?`) preserve the operand stack. -/
theorem locals_values_of_set?
    {locals updated : Wasm.Locals} {ri : Nat} {v : Wasm.Value}
    (hSet : locals.set? ri v = some updated) :
    updated.values = locals.values := by
  unfold Wasm.Locals.set? at hSet
  by_cases hParam : ri < locals.params.length
  · simp only [hParam, ↓reduceIte, Option.some.injEq] at hSet
    subst hSet
    rfl
  · by_cases hLoc : ri < locals.params.length + locals.locals.length
    · simp only [hParam, hLoc, ↓reduceIte, Option.some.injEq] at hSet
      subst hSet
      rfl
    · simp only [hParam, hLoc, ↓reduceIte] at hSet
      cases hSet

/-- Sequential composition of Talos `Wasm.exec` over list concatenation. -/
theorem exec_append
    {α : Type} {f : Nat} {m : Wasm.Module} {st : Wasm.Store α}
    {locals : Wasm.Locals} {p q : Wasm.Program} {host : Wasm.HostEnv α} :
    Wasm.exec f m st locals (p ++ q) host =
      match Wasm.exec f m st locals p host with
      | .Fallthrough nextStore nextLocals =>
          Wasm.exec f m nextStore nextLocals q host
      | other => other := by
  induction p generalizing st locals with
  | nil => simp only [List.nil_append, Wasm.exec]
  | cons inst tail ih =>
      simp only [List.cons_append, Wasm.exec]
      cases Wasm.execOne f m st locals inst host with
      | Fallthrough nextStore nextLocals => exact ih
      | Break _ _ _ => rfl
      | Return _ _ => rfl
      | Trap _ _ => rfl
      | Invalid _ => rfl
      | OutOfFuel => rfl
      | ReturnCall _ _ _ => rfl
      | Throwing _ _ _ _ => rfl

/-- Executing `[.call ix, .localSet ri]` at fuel `f + 1` after a successful
`Wasm.run f` that returns `v :: locals.values` and store `final` falls through
to `(final, updated)` and leaves the operand stack unchanged
(`updated.values = locals.values`). -/
theorem exec_call_localSet_of_run_success
    {α : Type} {f : Nat} {m : Wasm.Module} {ix ri : Nat}
    {st final : Wasm.Store α} {args : List Wasm.Value}
    {locals updated : Wasm.Locals} {v : Wasm.Value}
    {host : Wasm.HostEnv α}
    (hRun : Wasm.run f m ix st (args.reverse ++ locals.values) host =
      .Success (v :: locals.values) final)
    (hSet : locals.set? ri v = some updated) :
    Wasm.exec (f + 1) m st { locals with values := args.reverse ++ locals.values }
      [.call ix, .localSet ri] host = .Fallthrough final updated ∧
      updated.values = locals.values := by
  have hVals : updated.values = locals.values := locals_values_of_set? hSet
  have hSetStacked :
      ({ locals with values := v :: locals.values } : Wasm.Locals).set? ri v =
        some { updated with values := v :: locals.values } :=
    locals_set?_with_values (v :: locals.values) hSet
  have hUpdatedEq :
      ({ updated with values := locals.values } : Wasm.Locals) = updated := by
    cases updated
    simp only at hVals
    simp only [hVals]
  refine ⟨?_, hVals⟩
  rw [Wasm.exec_call_cons, hRun]
  simp only [Wasm.exec, Wasm.execOne.eq_def, hSetStacked, hUpdatedEq]

/-- Fuel exhaustion of `Wasm.run f` propagates directly through
`Wasm.exec (f + 1)` on `[.call ix, .localSet ri]`. -/
theorem exec_call_localSet_of_run_outOfFuel
    {α : Type} {f : Nat} {m : Wasm.Module} {ix ri : Nat}
    {st : Wasm.Store α} {args : List Wasm.Value}
    {locals : Wasm.Locals} {host : Wasm.HostEnv α}
    (hOOF : Wasm.run f m ix st (args.reverse ++ locals.values) host = .OutOfFuel) :
    Wasm.exec (f + 1) m st { locals with values := args.reverse ++ locals.values }
      [.call ix, .localSet ri] host = .OutOfFuel := by
  rw [Wasm.exec_call_cons, hOOF]

/-- When `updated.get ri = some v`, executing the self-reload prefix
`[.localGet ri, .localSet ri] ++ rest` at fuel `f + 1` is equivalent to
executing `rest` directly, with no assumptions on `rest`. -/
theorem exec_reload_local_append
    {α : Type} {f : Nat} {m : Wasm.Module} {ri : Nat}
    {final : Wasm.Store α} {updated : Wasm.Locals} {v : Wasm.Value}
    {rest : Wasm.Program} {host : Wasm.HostEnv α}
    (hGet : updated.get ri = some v) :
    Wasm.exec (f + 1) m final updated ([.localGet ri, .localSet ri] ++ rest) host =
      Wasm.exec (f + 1) m final updated rest host := by
  have hSetSelf : updated.set? ri v = some updated :=
    locals_set?_eq_self_of_get hGet
  have hSetStacked :
      ({ updated with values := v :: updated.values } : Wasm.Locals).set? ri v =
        some { updated with values := v :: updated.values } :=
    locals_set?_with_values (v :: updated.values) hSetSelf
  simp only [List.cons_append, List.nil_append, Wasm.exec, Wasm.execOne.eq_def,
    hGet, hSetStacked]

/-- Composing a fallthrough `chain` with the post-dispatch self-reload
`chain ++ [.localGet ri, .localSet ri] ++ rest` (left-associated as
`(chain ++ [.localGet ri, .localSet ri]) ++ rest` per Lean's `infixl` `++`)
reduces directly to executing `rest` from `(final, updated)`, with no
assumptions on `rest`. -/
theorem exec_chain_reload_local_append
    {α : Type} {f : Nat} {m : Wasm.Module} {ri : Nat}
    {st final : Wasm.Store α} {locals updated : Wasm.Locals} {v : Wasm.Value}
    {chain rest : Wasm.Program} {host : Wasm.HostEnv α}
    (hChain : Wasm.exec (f + 1) m st locals chain host = .Fallthrough final updated)
    (hGet : updated.get ri = some v) :
    Wasm.exec (f + 1) m st locals (chain ++ [.localGet ri, .localSet ri] ++ rest) host =
      Wasm.exec (f + 1) m final updated rest host := by
  rw [List.append_assoc, exec_append, hChain]
  exact exec_reload_local_append hGet

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
