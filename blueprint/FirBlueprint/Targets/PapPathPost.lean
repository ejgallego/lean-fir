import FirBlueprint.Targets.PapPathHit

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Total structured-Wasm execution cost of a resolved closure candidate chain
from chain entry through the selected body and back out through all nested
matcher labels.

The failed prefix `before` and matching candidate `selected` take
`3 * (before.length + 1)` steps (`structuredWasmResolvedClosureCandidateChainSelectedPrefixFinitePath`),
the selected body executes in `k` steps under the resulting `before.length + 1`
label frames to normal fallthrough, and `structuredWasmLeaveReplicatedClosureLabelsFinitePath`
exits those `before.length + 1` labels in `before.length + 1` steps, restoring
the operand stack `tail` and exposing `rest` in `4 * (before.length + 1) + k`
steps total. -/
theorem resolvedClosureCandidateChain_resumeFinitePath
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {initial final : Wasm.Store Host}
    {locals done : Wasm.Locals}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {tail : List Wasm.Value}
    {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    {k : Nat}
    (before : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (selected :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (suffix : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (closureLocal :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (hostSatisfies : hostEnv.Satisfies module spec)
    (failureClear : clearFailure initial = initial)
    (beforeNonmatching :
      ∀ candidate, candidate ∈ before →
        candidate.matched = (0 : UInt32))
    (selectedMatches : (selected.matched != 0) = true)
    (bodyPath :
      FinitePath (StructuredWasmStep module hostEnv) k
        ⟨selected.nextStore,
          .running { locals with values := tail } selected.targetBody,
          List.replicate before.length (.label 0 tail []) ++
            .label 0 tail rest :: frames⟩
        ⟨final, .running done [],
          List.replicate before.length (.label 0 tail []) ++
            .label 0 tail rest :: frames⟩) :
    FinitePath (StructuredWasmStep module hostEnv)
      (4 * (before.length + 1) + k)
      ⟨initial,
        .running { locals with values := tail }
          (resolvedClosureCandidateChain (before ++ selected :: suffix) ++
            rest),
        frames⟩
      ⟨final, .running { done with values := tail } rest, frames⟩ := by
  have prefixPath :=
    structuredWasmResolvedClosureCandidateChainSelectedPrefixFinitePath
      (module := module) (hostEnv := hostEnv) (spec := spec)
      (initial := initial) (locals := locals) (tail := tail) (rest := rest)
      (frames := frames) before selected suffix closureLocal hostSatisfies
      failureClear beforeNonmatching selectedMatches
  have leavePath :=
    structuredWasmLeaveReplicatedClosureLabelsFinitePath
      (module := module) (hostEnv := hostEnv) (store := final) (locals := done)
      (belowStack := tail) (rest := rest) (frames := frames) before.length
  have totalSteps :
      (3 * (before.length + 1) + k) + before.length.succ =
        4 * (before.length + 1) + k := by
    omega
  exact totalSteps ▸ (prefixPath.trans bodyPath).trans leavePath

/-- Step-cost comparison between the original resolved closure candidate chain
`before ++ selected :: suffix` and the filtered chain
`before.filter keep ++ selected :: suffix.filter keep`.

No label-stack independence of arbitrary bodies is assumed: the caller supplies
explicit `k`-step body paths at the original and filtered label stacks. Both
chains reach the same post-dispatch configuration, and filtering saves exactly
`4 * (before.filter (!keep ·)).length` structured steps (three matcher-dispatch
steps and one label-exit step per dropped failed prefix candidate). -/
theorem resolvedClosureCandidateChain_filtered_costComparison
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {initial final : Wasm.Store Host}
    {locals done : Wasm.Locals}
    {closureId : Lean.FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {tail : List Wasm.Value}
    {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    {k : Nat}
    (keep :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address → Bool)
    (before : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (selected :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (suffix : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (closureLocal :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (hostSatisfies : hostEnv.Satisfies module spec)
    (failureClear : clearFailure initial = initial)
    (beforeNonmatching :
      ∀ candidate, candidate ∈ before →
        candidate.matched = (0 : UInt32))
    (selectedMatches : (selected.matched != 0) = true)
    (originalBodyPath :
      FinitePath (StructuredWasmStep module hostEnv) k
        ⟨selected.nextStore,
          .running { locals with values := tail } selected.targetBody,
          List.replicate before.length (.label 0 tail []) ++
            .label 0 tail rest :: frames⟩
        ⟨final, .running done [],
          List.replicate before.length (.label 0 tail []) ++
            .label 0 tail rest :: frames⟩)
    (filteredBodyPath :
      FinitePath (StructuredWasmStep module hostEnv) k
        ⟨selected.nextStore,
          .running { locals with values := tail } selected.targetBody,
          List.replicate (before.filter keep).length (.label 0 tail []) ++
            .label 0 tail rest :: frames⟩
        ⟨final, .running done [],
          List.replicate (before.filter keep).length (.label 0 tail []) ++
            .label 0 tail rest :: frames⟩) :
    FinitePath (StructuredWasmStep module hostEnv)
      (4 * (before.length + 1) + k)
      ⟨initial,
        .running { locals with values := tail }
          (resolvedClosureCandidateChain (before ++ selected :: suffix) ++
            rest),
        frames⟩
      ⟨final, .running { done with values := tail } rest, frames⟩ ∧
    FinitePath (StructuredWasmStep module hostEnv)
      (4 * ((before.filter keep).length + 1) + k)
      ⟨initial,
        .running { locals with values := tail }
          (resolvedClosureCandidateChain
            (before.filter keep ++ selected :: suffix.filter keep) ++ rest),
        frames⟩
      ⟨final, .running { done with values := tail } rest, frames⟩ ∧
    4 * (before.length + 1) + k =
      4 * ((before.filter keep).length + 1) + k +
        4 * (before.filter (fun candidate => !keep candidate)).length := by
  have originalPath :=
    resolvedClosureCandidateChain_resumeFinitePath
      before selected suffix closureLocal hostSatisfies failureClear
      beforeNonmatching selectedMatches originalBodyPath
  have filteredNonmatching :
      ∀ candidate, candidate ∈ before.filter keep →
        candidate.matched = (0 : UInt32) := by
    intro candidate hMem
    exact beforeNonmatching candidate (List.mem_of_mem_filter hMem)
  have filteredPath :=
    resolvedClosureCandidateChain_resumeFinitePath
      (before.filter keep) selected (suffix.filter keep) closureLocal
      hostSatisfies failureClear filteredNonmatching selectedMatches
      filteredBodyPath
  have lenSplit := list_length_eq_filter_add_filter_not before keep
  refine ⟨originalPath, filteredPath, ?_⟩
  omega


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
