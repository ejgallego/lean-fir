import FirTalos.ConcreteStructuredSimulation

/-!
# Simultaneous hit-path refinement for filtered closure-dispatch chains

This target module compares the actual `StructuredWasmStep` execution of an
arbitrary resolved closure-dispatch candidate chain `before ++ chosen :: suffix`
against its filtered counterpart
`before.filter keep ++ chosen :: suffix.filter keep` when every candidate in
`before` mismatches (`matched = 0`) and `chosen` matches (`matched = 1`).

Both chains execute via `structuredWasmResolvedClosureCandidateChainSelectedPrefixFinitePath`
into the exact same `chosen.targetBody` and `chosen.nextStore`, differing only
in the number of failed-matcher steps and empty conditional labels
(`before.length` vs `(before.filter keep).length`).  We record the exact step
difference `3 * (before.filter (fun c => !keep c)).length` and the exact
characterization of strict step savings.
-/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

theorem list_length_eq_filter_add_filter_not
    {α : Type*} (xs : List α) (keep : α → Bool) :
    xs.length =
      (xs.filter keep).length + (xs.filter (fun c => !keep c)).length := by
  induction xs with
  | nil =>
      simp
  | cons x xs ih =>
      cases h : keep x with
      | false =>
          simp only [List.filter_cons, h, Bool.false_eq_true, Bool.not_false,
            ↓reduceIte, List.length_cons]
          omega
      | true =>
          simp only [List.filter_cons, h, Bool.false_eq_true, Bool.not_true,
            ↓reduceIte, List.length_cons]
          omega

private theorem list_filter_length_lt_iff
    {α : Type*} (xs : List α) (keep : α → Bool) :
    (xs.filter keep).length < xs.length ↔ ∃ c ∈ xs, keep c = false := by
  induction xs with
  | nil =>
      simp
  | cons x xs ih =>
      cases h : keep x with
      | false =>
          simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          constructor
          · intro _
            exact ⟨x, List.mem_cons_self, h⟩
          · intro _
            have hle := List.length_filter_le keep xs
            omega
      | true =>
          simp only [List.filter_cons, h, ↓reduceIte, List.length_cons,
            Nat.add_lt_add_iff_right, ih]
          constructor
          · rintro ⟨c, hc, hfalse⟩
            exact ⟨c, List.mem_cons_of_mem x hc, hfalse⟩
          · rintro ⟨c, hc, hfalse⟩
            rcases List.mem_cons.mp hc with rfl | hc'
            · simp [h] at hfalse
            · exact ⟨c, hc', hfalse⟩

/-- Exact hit-prefix step-count decomposition and difference between an original
failed-matcher prefix `before` and its filtered prefix `before.filter keep`. -/
theorem papClosureDispatchHitPrefixStepCount_eq_filtered_add_dropped
    {α : Type*} (before : List α) (keep : α → Bool) :
    3 * (before.length + 1) =
        3 * ((before.filter keep).length + 1) +
          3 * (before.filter (fun c => !keep c)).length ∧
      3 * (before.length + 1) - 3 * ((before.filter keep).length + 1) =
        3 * (before.filter (fun c => !keep c)).length := by
  have hlen := list_length_eq_filter_add_filter_not before keep
  constructor <;> omega

/-- Filtering a failed-matcher prefix `before` strictly reduces the closure
dispatch hit-prefix step count if and only if at least one candidate in `before`
is dropped by `keep`. -/
theorem papClosureDispatchHitPrefixStepCount_lt_iff
    {α : Type*} (before : List α) (keep : α → Bool) :
    3 * ((before.filter keep).length + 1) < 3 * (before.length + 1) ↔
      ∃ c ∈ before, keep c = false := by
  have hlt := list_filter_length_lt_iff before keep
  constructor
  · intro h
    exact hlt.mp (by omega)
  · intro h
    have h' := hlt.mpr h
    omega

/-- Simultaneous `StructuredWasmStep` finite-path theorem for an original
resolved closure-dispatch chain `before ++ chosen :: suffix` and its filtered
chain `before.filter keep ++ chosen :: suffix.filter keep`.

Both chains reach the exact same `chosen.targetBody` and `chosen.nextStore`
under `locals`, with `before.length` and `(before.filter keep).length`
replicated empty labels respectively, saving exactly
`3 * (before.filter (fun c => !keep c)).length` structured steps, with strict
saving if and only if some candidate in `before` satisfies `keep c = false`. -/
theorem papClosureDispatchSimultaneousHitPrefixFinitePaths
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (before : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (chosen :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (suffix : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (keep :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address → Bool)
    (closureLocal :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (hostSatisfies : hostEnv.Satisfies module spec)
    (failureClear : clearFailure initial = initial)
    (beforeNonmatching : ∀ c ∈ before, c.matched = (0 : UInt32))
    (chosenMatched : chosen.matched = (1 : UInt32)) :
    FinitePath (StructuredWasmStep module hostEnv)
        (3 * (before.length + 1))
        ⟨initial,
          .running locals
            (resolvedClosureCandidateChain (before ++ chosen :: suffix) ++
              rest),
          frames⟩
        ⟨chosen.nextStore,
          .running locals chosen.targetBody,
          List.replicate before.length (.label 0 locals.values []) ++
            .label 0 locals.values rest :: frames⟩ ∧
      FinitePath (StructuredWasmStep module hostEnv)
        (3 * ((before.filter keep).length + 1))
        ⟨initial,
          .running locals
            (resolvedClosureCandidateChain
                (before.filter keep ++ chosen :: suffix.filter keep) ++
              rest),
          frames⟩
        ⟨chosen.nextStore,
          .running locals chosen.targetBody,
          List.replicate (before.filter keep).length
              (.label 0 locals.values []) ++
            .label 0 locals.values rest :: frames⟩ ∧
      3 * (before.length + 1) =
        3 * ((before.filter keep).length + 1) +
          3 * (before.filter (fun c => !keep c)).length ∧
      3 * (before.length + 1) - 3 * ((before.filter keep).length + 1) =
        3 * (before.filter (fun c => !keep c)).length ∧
      (3 * ((before.filter keep).length + 1) < 3 * (before.length + 1) ↔
        ∃ c ∈ before, keep c = false) := by
  have chosenMatches : (chosen.matched != 0) = true := by
    rw [chosenMatched]
    decide
  have filteredNonmatching :
      ∀ c ∈ before.filter keep, c.matched = (0 : UInt32) := by
    intro c hc
    exact beforeNonmatching c (List.mem_filter.mp hc).1
  have origPath :=
    structuredWasmResolvedClosureCandidateChainSelectedPrefixFinitePath
      (tail := locals.values) (rest := rest) (frames := frames)
      before chosen suffix closureLocal hostSatisfies failureClear
      beforeNonmatching chosenMatches
  have filteredPath :=
    structuredWasmResolvedClosureCandidateChainSelectedPrefixFinitePath
      (tail := locals.values) (rest := rest) (frames := frames)
      (before.filter keep) chosen (suffix.filter keep) closureLocal
      hostSatisfies failureClear filteredNonmatching chosenMatches
  obtain ⟨hAdd, hSub⟩ :=
    papClosureDispatchHitPrefixStepCount_eq_filtered_add_dropped before keep
  have hLt := papClosureDispatchHitPrefixStepCount_lt_iff before keep
  exact ⟨origPath, filteredPath, hAdd, hSub, hLt⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
